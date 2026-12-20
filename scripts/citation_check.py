#!/usr/bin/env python3
"""citation_check.py - generate and validate citation metadata for BenFrohman paper/Lean repos.

Modes:
  --generate   write a compliant CFF 1.2.0 CITATION.cff (sole author Benjamin Stanley Frohman)
  --check      (default) validate CITATION.cff, README citation section / Zenodo DOI,
               bibliography presence and citation density in tracked .tex papers, and
               banned-word hygiene of the citation files.

Uses only the Python standard library (PyYAML is used for CITATION.cff when installed).
Exit status: 0 = all checks pass, 1 = at least one check failed, 2 = usage error.

Author: Benjamin Stanley Frohman
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys

CFF_VERSION = "1.2.0"
AUTHOR_FAMILY = "Frohman"
AUTHOR_GIVEN = "Benjamin Stanley"
ORCID_ID = "0009-0006-7068-3718"
ORCID_URL = "https://orcid.org/" + ORCID_ID
AFFILIATION = "Independent Researcher"
LICENSE = "Apache-2.0"
REPO_PREFIX = "https://github.com/BenFrohman/"
DEFAULT_MESSAGE = "If you use this software or its accompanying paper, please cite it as below."

AI_AUTHOR_RE = re.compile(
    r"\b(grok|chatgpt|gpt-?[0-9a-z]*|openai|claude|anthropic|gemini|copilot|llm|"
    r"artificial intelligence|ai assistant|pumpkin)\b",
    re.I,
)
BANNED_RE = re.compile("|".join(a + b for a, b in (("appro", "ved"), ("pend", "ing"), ("await", "ing"))), re.I)

CITE_CMD_RE = re.compile(
    r"\\(?:cite|citep|citet|citealp|citealt|citeauthor|citeyear|citeyearpar|autocite|"
    r"parencite|textcite|footcite|nocite|Cite|Citep|Citet)\*?\s*(?:\[[^\]]*\]\s*){0,2}\{([^}]*)\}"
)
BIBITEM_RE = re.compile(r"\\bibitem\s*(?:\[[^\]]*\]\s*)?\{([^}]*)\}")
BIB_ENTRY_RE = re.compile(r"@(\w+)\s*\{\s*([^,\s]+)\s*,", re.I)
NON_ENTRY_TYPES = {"comment", "preamble", "string"}


# --------------------------------------------------------------------------- YAML
def load_yaml(text: str):
    """Parse YAML with PyYAML when available, else with a small parser for the
    block-mapping / block-sequence subset used by CITATION.cff files."""
    try:
        import yaml  # type: ignore
    except ImportError:
        return _mini_yaml(text)
    return yaml.safe_load(text)


def _scalar(s: str):
    s = s.strip()
    if len(s) >= 2 and s[0] == s[-1] and s[0] in "\"'":
        inner = s[1:-1]
        return inner.replace('\\"', '"') if s[0] == '"' else inner.replace("''", "'")
    if s in ("", "~", "null", "Null", "NULL"):
        return None
    if s in ("true", "True", "TRUE"):
        return True
    if s in ("false", "False", "FALSE"):
        return False
    if re.fullmatch(r"-?\d+", s):
        return int(s)
    if re.fullmatch(r"-?\d+\.\d+", s):
        return float(s)
    if s.startswith("[") and s.endswith("]"):
        body = s[1:-1].strip()
        return [_scalar(x) for x in _split_flow(body)] if body else []
    return s


def _split_flow(body: str):
    out, cur, q = [], "", None
    for ch in body:
        if q:
            cur += ch
            if ch == q:
                q = None
        elif ch in "\"'":
            q = ch
            cur += ch
        elif ch == ",":
            out.append(cur)
            cur = ""
        else:
            cur += ch
    if cur.strip():
        out.append(cur)
    return out


def _strip_comment(line: str) -> str:
    q = None
    for i, ch in enumerate(line):
        if q:
            if ch == q:
                q = None
        elif ch in "\"'":
            q = ch
        elif ch == "#" and (i == 0 or line[i - 1] in " \t"):
            return line[:i]
    return line


def _mini_yaml(text: str):
    lines = []
    for raw in text.splitlines():
        if raw.strip() in ("---", "..."):
            continue
        s = _strip_comment(raw).rstrip()
        if not s.strip():
            continue
        if s[: len(s) - len(s.lstrip())].find("\t") >= 0:
            raise ValueError("tabs are not allowed for YAML indentation")
        lines.append((len(s) - len(s.lstrip(" ")), s.strip()))
    if not lines:
        return None
    value, idx = _parse_block(lines, 0, lines[0][0])
    if idx != len(lines):
        raise ValueError("unexpected content at line content: %r" % lines[idx][1])
    return value


KEY_RE = re.compile(r"""^(?:"([^"]*)"|'([^']*)'|([^:]+?))\s*:(?:\s+(.*))?$""")


def _parse_block(lines, i, indent):
    if lines[i][1].startswith("- ") or lines[i][1] == "-":
        return _parse_seq(lines, i, indent)
    return _parse_map(lines, i, indent)


def _parse_seq(lines, i, indent):
    out = []
    while i < len(lines) and lines[i][0] == indent and (lines[i][1].startswith("- ") or lines[i][1] == "-"):
        item = lines[i][1][1:].strip()
        i += 1
        if item == "":
            if i < len(lines) and lines[i][0] > indent:
                v, i = _parse_block(lines, i, lines[i][0])
                out.append(v)
            else:
                out.append(None)
        elif KEY_RE.match(item) and not item.startswith(("\"", "'")) or (
            KEY_RE.match(item) and item.startswith(("\"", "'")) and ":" in item
        ):
            # sequence of mappings: rewrite the first key as a virtual line
            sub_indent = indent + 2
            virt = [(sub_indent, item)]
            j = i
            while j < len(lines) and lines[j][0] > indent and not (
                lines[j][0] == sub_indent and lines[j][1].startswith("- ")
            ):
                virt.append(lines[j])
                j += 1
            # nested sequences directly under a "- key:" item may sit at sub_indent
            v, k = _parse_map(virt, 0, sub_indent, seq_ok_same_indent=True)
            if k != len(virt):
                raise ValueError("could not parse list item: %r" % item)
            out.append(v)
            i = j
        else:
            out.append(_scalar(item))
    return out, i


def _parse_map(lines, i, indent, seq_ok_same_indent=False):
    out = {}
    while i < len(lines) and lines[i][0] == indent:
        m = KEY_RE.match(lines[i][1])
        if not m or lines[i][1].startswith("- "):
            break
        key = m.group(1) if m.group(1) is not None else (m.group(2) if m.group(2) is not None else m.group(3).strip())
        rest = m.group(4)
        i += 1
        if rest is not None and rest.strip() in ("|", ">", "|-", ">-", "|+", ">+"):
            block = []
            while i < len(lines) and lines[i][0] > indent:
                block.append(lines[i][1])
                i += 1
            out[key] = ("\n" if rest.strip().startswith("|") else " ").join(block)
        elif rest is None or rest.strip() == "":
            if i < len(lines) and (
                lines[i][0] > indent
                or (seq_ok_same_indent and lines[i][0] == indent and lines[i][1].startswith("- "))
                or (lines[i][0] == indent and lines[i][1].startswith("- "))
            ):
                if lines[i][1].startswith("- ") and lines[i][0] <= indent:
                    v, i = _parse_seq(lines, i, lines[i][0])
                else:
                    v, i = _parse_block(lines, i, lines[i][0])
                out[key] = v
            else:
                out[key] = None
        else:
            out[key] = _scalar(rest)
    return out, i


# --------------------------------------------------------------------------- helpers
class Report:
    def __init__(self):
        self.lines = []
        self.failures = 0
        self.warnings = 0

    def ok(self, msg):
        self.lines.append("[PASS] " + msg)

    def fail(self, msg):
        self.failures += 1
        self.lines.append("[FAIL] " + msg)

    def warn(self, msg):
        self.warnings += 1
        self.lines.append("[WARN] " + msg)

    def info(self, msg):
        self.lines.append("[INFO] " + msg)


def tracked_files(root: str):
    try:
        out = subprocess.run(
            ["git", "-C", root, "ls-files", "-z"], capture_output=True, check=True
        ).stdout.decode("utf-8", "replace")
        files = [f for f in out.split("\0") if f]
        if files:
            return files
    except Exception:
        pass
    files = []
    for dp, dns, fns in os.walk(root):
        dns[:] = [d for d in dns if d not in (".git", ".lake", "node_modules", "_build")]
        for fn in fns:
            files.append(os.path.relpath(os.path.join(dp, fn), root))
    return sorted(files)


def read(path: str) -> str:
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def yaml_quote(s: str) -> str:
    return '"' + s.replace("\\", "\\\\").replace('"', '\\"') + '"'


# --------------------------------------------------------------------------- generate
def generate(args) -> int:
    root = args.root
    repo_url = args.repo_url.rstrip("/")
    if repo_url.endswith(".git"):
        repo_url = repo_url[:-4]
    lines = [
        "cff-version: " + CFF_VERSION,
        "message: " + yaml_quote(args.message or DEFAULT_MESSAGE),
        "title: " + yaml_quote(args.title),
        "type: software",
        "authors:",
        "  - family-names: " + AUTHOR_FAMILY,
        "    given-names: " + AUTHOR_GIVEN,
        "    orcid: " + yaml_quote(ORCID_URL),
        "    affiliation: " + yaml_quote(AFFILIATION),
    ]
    if args.version:
        lines.append("version: " + yaml_quote(args.version))
    if args.date_released:
        lines.append("date-released: " + yaml_quote(args.date_released))
    lines += [
        "license: " + LICENSE,
        "repository-code: " + yaml_quote(repo_url),
        "url: " + yaml_quote(repo_url),
    ]
    if args.doi:
        doi = args.doi.replace("https://doi.org/", "").strip()
        if not re.fullmatch(r"10\.\d{4,9}/\S+", doi):
            print("error: --doi must look like 10.xxxx/yyyy (got %r)" % args.doi, file=sys.stderr)
            return 2
        lines.append("doi: " + yaml_quote(doi))
    if args.keywords:
        lines.append("keywords:")
        for kw in args.keywords:
            lines.append("  - " + yaml_quote(kw))
    text = "\n".join(lines) + "\n"
    if BANNED_RE.search(text):
        print("error: generated text contains a disallowed word", file=sys.stderr)
        return 2
    out = args.output or os.path.join(root, "CITATION.cff")
    if os.path.exists(out) and not args.force:
        print("error: %s exists; pass --force to overwrite" % out, file=sys.stderr)
        return 2
    with open(out, "w", encoding="utf-8") as fh:
        fh.write(text)
    print("wrote " + out)
    return 0


# --------------------------------------------------------------------------- checks
def check_authors(rep: Report, authors, where: str):
    if not isinstance(authors, list) or not authors:
        rep.fail("%s: authors list missing or empty" % where)
        return
    if len(authors) != 1:
        rep.fail("%s: expected exactly one author (Benjamin Stanley Frohman), found %d" % (where, len(authors)))
    for a in authors:
        if not isinstance(a, dict):
            rep.fail("%s: author entry is not a mapping: %r" % (where, a))
            continue
        blob = " ".join(str(v) for v in a.values())
        if AI_AUTHOR_RE.search(blob) or "name" in a and AI_AUTHOR_RE.search(str(a.get("name"))):
            rep.fail("%s: an AI system appears to be listed as an author: %r" % (where, a))
        fam = str(a.get("family-names", "")).strip()
        giv = str(a.get("given-names", "")).strip()
        if fam != AUTHOR_FAMILY or giv != AUTHOR_GIVEN:
            rep.fail("%s: author is %r %r, expected %r %r" % (where, giv, fam, AUTHOR_GIVEN, AUTHOR_FAMILY))
        else:
            orcid = str(a.get("orcid", "")).strip()
            if orcid != ORCID_URL:
                rep.fail("%s: author ORCID is %r, expected %r" % (where, orcid, ORCID_URL))
            else:
                rep.ok("%s: sole author %s %s, ORCID %s" % (where, giv, fam, ORCID_URL))


def check_cff(rep: Report, root: str, run_cffconvert: bool):
    path = os.path.join(root, "CITATION.cff")
    if not os.path.isfile(path):
        rep.fail("CITATION.cff: file not found at repository root")
        return
    text = read(path)
    try:
        data = load_yaml(text)
    except Exception as exc:  # noqa: BLE001
        rep.fail("CITATION.cff: not valid YAML (%s)" % exc)
        return
    if not isinstance(data, dict):
        rep.fail("CITATION.cff: top level is not a mapping")
        return
    rep.ok("CITATION.cff: present and valid YAML")
    if str(data.get("cff-version")) != CFF_VERSION:
        rep.fail("CITATION.cff: cff-version is %r, expected %s" % (data.get("cff-version"), CFF_VERSION))
    else:
        rep.ok("CITATION.cff: cff-version %s" % CFF_VERSION)
    for field in ("message", "title"):
        if not str(data.get(field) or "").strip():
            rep.fail("CITATION.cff: required field %r missing" % field)
    check_authors(rep, data.get("authors"), "CITATION.cff")
    if str(data.get("license", "")).strip() != LICENSE:
        rep.fail("CITATION.cff: license is %r, expected %s" % (data.get("license"), LICENSE))
    else:
        rep.ok("CITATION.cff: license %s" % LICENSE)
    rc = str(data.get("repository-code", "")).strip()
    if not rc.startswith(REPO_PREFIX):
        rep.fail("CITATION.cff: repository-code %r does not start with %s" % (rc, REPO_PREFIX))
    else:
        rep.ok("CITATION.cff: repository-code %s" % rc)
    pc = data.get("preferred-citation")
    if isinstance(pc, dict):
        check_authors(rep, pc.get("authors"), "CITATION.cff preferred-citation")
    doi = data.get("doi")
    if doi:
        if re.fullmatch(r"10\.\d{4,9}/\S+", str(doi)):
            rep.info("CITATION.cff: doi %s" % doi)
        else:
            rep.fail("CITATION.cff: doi %r is not a well-formed DOI" % doi)
    if BANNED_RE.search(text):
        hits = sorted({m.group(0).lower() for m in BANNED_RE.finditer(text)})
        rep.fail("CITATION.cff: contains disallowed word(s): %s" % ", ".join(hits))
    else:
        rep.ok("CITATION.cff: wording hygiene clean")
    if run_cffconvert:
        exe = shutil.which("cffconvert")
        if not exe:
            rep.info("cffconvert not installed; schema validation done by the built-in checks above")
        else:
            p = subprocess.run([exe, "--validate", "-i", path], capture_output=True, text=True)
            msg = (p.stdout + p.stderr).strip().replace("\n", " ")
            if p.returncode == 0:
                rep.ok("cffconvert --validate: %s" % (msg or "valid"))
            else:
                rep.fail("cffconvert --validate failed: %s" % msg)


def check_readme(rep: Report, root: str):
    path = None
    for cand in ("README.md", "README.MD", "readme.md", "README"):
        if os.path.isfile(os.path.join(root, cand)):
            path = os.path.join(root, cand)
            break
    if not path:
        rep.fail("README: no README file found")
        return
    text = read(path)
    name = os.path.basename(path)
    if re.search(r"^#{1,6}\s*(citation|how to cite|citing this (repository|work))\b", text, re.I | re.M):
        rep.ok("%s: citation section heading present" % name)
    else:
        rep.fail("%s: no citation section heading (expected '## Citation' or '## How to Cite')" % name)
    if "CITATION.cff" in text:
        rep.ok("%s: references CITATION.cff" % name)
    else:
        rep.fail("%s: does not reference CITATION.cff" % name)
    live = re.search(r"10\.5281/zenodo\.\d+", text)
    if live:
        rep.ok("%s: live Zenodo DOI link present (%s)" % (name, live.group(0)))
    elif re.search(r"zenodo\s+doi", text, re.I):
        rep.ok("%s: explicit Zenodo DOI placeholder present" % name)
    else:
        rep.fail("%s: neither a live 10.5281/zenodo. DOI link nor a 'Zenodo DOI' placeholder found" % name)


def strip_tex_comments(src: str) -> str:
    out = []
    for line in src.splitlines():
        res, i = "", 0
        while i < len(line):
            ch = line[i]
            if ch == "\\" and i + 1 < len(line):
                res += line[i : i + 2]
                i += 2
                continue
            if ch == "%":
                break
            res += ch
            i += 1
        out.append(res)
    return "\n".join(out)


def tex_word_count(src: str) -> int:
    body = src
    m = re.search(r"\\begin\{document\}", body)
    if m:
        body = body[m.end():]
    body = re.split(r"\\begin\{thebibliography\}|\\bibliography\s*\{|\\printbibliography|\\end\{document\}", body)[0]
    body = re.sub(r"\\begin\{(verbatim|lstlisting)\}.*?\\end\{\1\}", " ", body, flags=re.S)
    body = CITE_CMD_RE.sub(" ", body)
    body = re.sub(r"\\(label|ref|eqref|autoref|cref|Cref|input|include|includegraphics|usepackage|documentclass|bibliographystyle)\s*(\[[^\]]*\])?\s*\{[^}]*\}", " ", body)
    body = re.sub(r"\\[a-zA-Z@]+\*?", " ", body)
    body = re.sub(r"[{}$&_^~\\]", " ", body)
    return len([w for w in body.split() if re.search(r"[A-Za-z0-9]", w)])


def bib_entries(src: str):
    keys = []
    for m in BIB_ENTRY_RE.finditer(src):
        if m.group(1).lower() not in NON_ENTRY_TYPES:
            keys.append(m.group(2))
    return keys


def check_papers(rep: Report, root: str, files, args) -> bool:
    tex = [f for f in files if f.endswith(".tex") and not f.startswith((".lake/", "build/"))]
    bibs = [f for f in files if f.endswith(".bib")]
    if not tex:
        rep.info("no tracked .tex papers; bibliography and citation-density checks skipped")
        return True
    rep.info("tracked .tex files: " + ", ".join(tex))
    rep.info("tracked .bib files: " + (", ".join(bibs) if bibs else "(none)"))

    bib_keys = {}
    for b in bibs:
        for k in bib_entries(read(os.path.join(root, b))):
            bib_keys.setdefault(k, b)

    inline_keys = []
    cited = []
    cite_occurrences = 0
    words = 0
    uses_bibtex = False
    bib_sources_referenced = set()
    for t in tex:
        src = strip_tex_comments(read(os.path.join(root, t)))
        words += tex_word_count(src)
        inline_keys += [k.strip() for k in BIBITEM_RE.findall(src)]
        if re.search(r"\\(bibliography|addbibresource)\s*(\[[^\]]*\])?\s*\{", src) or "\\printbibliography" in src:
            uses_bibtex = True
            for m in re.finditer(r"\\(?:bibliography|addbibresource)\s*(?:\[[^\]]*\])?\s*\{([^}]*)\}", src):
                for n in m.group(1).split(","):
                    bib_sources_referenced.add(n.strip())
        for m in CITE_CMD_RE.finditer(src):
            keys = [k.strip() for k in m.group(1).split(",") if k.strip()]
            if keys == ["*"]:
                continue
            cite_occurrences += 1
            cited += keys

    inline_set = list(dict.fromkeys(inline_keys))
    # Bibliography entries: inline \bibitem entries plus .bib entries.
    total_bib = len(inline_set) + len(bib_keys)
    known = set(inline_set) | set(bib_keys)
    unique_cited = list(dict.fromkeys(cited))
    undefined = [k for k in unique_cited if k not in known]
    uncited = sorted(k for k in known if k not in set(unique_cited))

    has_source = bool(inline_set) or bool(bib_keys)
    if has_source:
        rep.ok("bibliography source present (%d \\bibitem entries in .tex, %d entries in .bib files)"
               % (len(inline_set), len(bib_keys)))
    else:
        rep.fail("no bibliography source: no \\bibitem in a thebibliography environment and no .bib entries")
    if bib_keys and not uses_bibtex:
        rep.warn(".bib file(s) present but no tracked .tex uses \\bibliography/\\addbibresource; "
                 "the .bib entries are not typeset unless wired in")

    density = (len(cited) / words * 1000.0) if words else 0.0
    rep.info("bibliography entries total: %d" % total_bib)
    rep.info("\\cite-family occurrences: %d (counting each command once)" % cite_occurrences)
    rep.info("cited key instances: %d (each key inside multi-key \\cite{a,b} counted)" % len(cited))
    rep.info("unique cited keys: %d %s" % (len(unique_cited), sorted(unique_cited)))
    rep.info("approximate body word count: %d" % words)
    rep.info("citation density: %.2f cited keys per 1000 words" % density)
    if uncited:
        rep.info("bibliography entries not cited in the text: %d %s" % (len(uncited), uncited))

    ok = has_source
    if total_bib < args.min_bib_entries:
        rep.fail("bibliography entries %d < minimum %d" % (total_bib, args.min_bib_entries))
        ok = False
    else:
        rep.ok("bibliography entries %d >= minimum %d" % (total_bib, args.min_bib_entries))
    if len(cited) < args.min_citations:
        rep.fail("cited key instances %d < minimum %d" % (len(cited), args.min_citations))
        ok = False
    else:
        rep.ok("cited key instances %d >= minimum %d" % (len(cited), args.min_citations))
    if density + 1e-9 < args.min_citations_per_1000_words:
        rep.fail("citation density %.2f < minimum %.2f per 1000 words"
                 % (density, args.min_citations_per_1000_words))
        ok = False
    else:
        rep.ok("citation density %.2f >= minimum %.2f per 1000 words"
               % (density, args.min_citations_per_1000_words))
    if undefined:
        msg = "cited keys with no bibliography entry: %s" % undefined
        if args.allow_undefined_citations:
            rep.warn(msg)
        else:
            rep.fail(msg)
            ok = False
    elif unique_cited:
        rep.ok("every cited key resolves to a bibliography entry")
    return ok


def check(args) -> int:
    root = os.path.abspath(args.root)
    rep = Report()
    files = tracked_files(root)
    print("citation_check --check  root=%s" % root)
    print("-" * 72)
    check_cff(rep, root, not args.no_cffconvert)
    check_readme(rep, root)
    check_papers(rep, root, files, args)
    if args.hygiene_all:
        for f in files:
            p = os.path.join(root, f)
            if f.endswith((".md", ".cff", ".yml", ".yaml", ".tex", ".bib", ".py")) and os.path.isfile(p):
                if BANNED_RE.search(read(p)):
                    rep.fail("%s: contains a disallowed wording (see the wording list in this script)" % f)
    for line in rep.lines:
        print(line)
    print("-" * 72)
    status = "PASS" if rep.failures == 0 else "FAIL"
    print("CITATION CHECK %s: %d failure(s), %d warning(s)" % (status, rep.failures, rep.warnings))
    return 0 if rep.failures == 0 else 1


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--check", action="store_true", help="validate citation metadata (default)")
    mode.add_argument("--generate", action="store_true", help="generate CITATION.cff")
    ap.add_argument("--root", default=".", help="repository root (default: current directory)")
    # generate options
    ap.add_argument("--title")
    ap.add_argument("--repo-url")
    ap.add_argument("--doi", help="existing DOI only; never invent one")
    ap.add_argument("--version")
    ap.add_argument("--date-released")
    ap.add_argument("--message")
    ap.add_argument("--keyword", dest="keywords", action="append")
    ap.add_argument("--output", help="output path for --generate (default: <root>/CITATION.cff)")
    ap.add_argument("--force", action="store_true", help="overwrite an existing CITATION.cff")
    # check options
    ap.add_argument("--min-bib-entries", type=int, default=3)
    ap.add_argument("--min-citations", type=int, default=3,
                    help="minimum cited key instances across tracked .tex files (default 3)")
    ap.add_argument("--min-citations-per-1000-words", type=float, default=1.0)
    ap.add_argument("--allow-undefined-citations", action="store_true",
                    help="report cited keys without a bibliography entry as warnings instead of failures")
    ap.add_argument("--no-cffconvert", action="store_true", help="skip running cffconvert --validate")
    ap.add_argument("--hygiene-all", action="store_true",
                    help="also scan tracked text files for disallowed wording")
    args = ap.parse_args(argv)
    if args.generate:
        if not args.title or not args.repo_url:
            ap.error("--generate requires --title and --repo-url")
        return generate(args)
    return check(args)


if __name__ == "__main__":
    sys.exit(main())
