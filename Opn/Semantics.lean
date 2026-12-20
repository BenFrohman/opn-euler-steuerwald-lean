/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Opn.Basic
import Opn.Euler
import Opn.SteuerwaldWiring
import Opn.BoundedNonExistence

/-!
# Truth Gate: the semantics lock for `docs/opn_formalization_preprint.tex`

For every theorem or corollary that the paper states with a Lean name there is one lock entry
`<id>`, consisting of

* `paper_claim_<id>`: an independent transcription of what the paper says, written inside the
  `PAPER TRANSCRIPTION` region below in Mathlib vocabulary only (natural numbers, `Nat.Prime`,
  `Nat.divisors`, `Nat.ModEq`, `padicValNat`, `Finset.sum`, `Finset.prod`, divisibility). It never
  mentions a constant of the development (`Opn.*`, `steuerwald`, `prime_dvd_cyclotomic`), and it is
  never an alias of `formal_claim_<id>`: "odd perfect" is written out as `n` odd, `0 < n` and the sum
  of the divisors equal to `2 * n`; the Euler form is written out as an existential statement; the
  cyclotomic value `Φ_r(q)` is written out as `1 + q + ⋯ + q ^ (r - 1)`; exponents are
  `padicValNat`, not `Nat.factorization`;
* `formal_claim_<id>`: the statement of the Lean theorem, verbatim;
* `intended_correspondence_<id> : formal_claim_<id> ↔ paper_claim_<id>`, proved in both directions
  (never `Iff.rfl`);
* the public theorem `<name>_locked : paper_claim_<id>`, obtained only as
  `(intended_correspondence_<id>).mp` applied to the Lean theorem.

`scripts/verify-lock.sh` checks all of this and pins it by sha256 in `truth-gate.lock.json`.
Never edit this file or the lock to make the gate pass (see `TRUTH_GATE.md`).

**Transcription status: APPROVED** (Frohman, Benjamin Stanley), in his own typed words on 2026-12-09:
"Ok approved then. Thanks." (23:30 CT) and "100% agree" (23:31 CT). A green gate certifies only that each
public theorem inhabits the locked proposition.

Nothing here is conditional on an unproved statement: every locked statement is proved outright.
Theorem `thm:steuerwald` has the Euler form as an explicit hypothesis, exactly as the paper states it.
The existence of an odd perfect number is open; it is neither assumed nor claimed anywhere.
-/

namespace Opn.Semantics

-- BEGIN PAPER TRANSCRIPTION
/-- Theorem `thm:cyclotomic`: for primes `r`, `q`, `ℓ`, if `ℓ` divides `1 + q + ⋯ + q ^ (r - 1)`
(the value `Φ_r(q)`, written out), then `ℓ = r` or `ℓ ≡ 1 (mod r)`.
@paper: docs/opn_formalization_preprint.tex
@sha256: a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac
@quote: "Let $r$, $q$ and $\ell$ be primes such that $\ell$ divides $\Phi_r(q)=1+q+\dots+q^{r-1}$. Then $\ell=r$ or $\ell\equiv1\pmod r$." -/
def paper_claim_cyclotomic : Prop :=
  ∀ r q ℓ : ℕ, r.Prime → q.Prime → ℓ.Prime →
    ℓ ∣ ∑ i ∈ Finset.range r, q ^ i → ℓ = r ∨ Nat.ModEq r ℓ 1

/-- Theorem `thm:euler`: every odd perfect number (`n` odd, positive, the sum of its divisors equal
to `2 n`) is `p ^ α * m ^ 2` with `p` prime, `p ≡ α ≡ 1 (mod 4)` and `gcd p m = 1`.
@paper: docs/opn_formalization_preprint.tex
@sha256: a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac
@quote: "A positive integer $n$ is \emph{perfect} if $\sigma(n)=2n$, where $\sigma(n)$ is the sum of the"
@quote: "Let $n$ be an odd perfect number. Then $n=p^{\alpha}m^{2}$ with $p$ prime, $p\equiv\alpha\equiv1\pmod 4$ and $\gcd(p,m)=1$." -/
def paper_claim_euler : Prop :=
  ∀ n : ℕ, Odd n → 0 < n → ∑ d ∈ n.divisors, d = 2 * n →
    ∃ p α m : ℕ, p.Prime ∧ Nat.ModEq 4 p 1 ∧ Nat.ModEq 4 α 1 ∧ Nat.Coprime p m ∧ n = p ^ α * m ^ 2

/-- Theorem `thm:steuerwald`: for an odd perfect number `n = p ^ α * m ^ 2` in Euler form, it is not
the case that every prime `q ∣ m` divides `n` to the exact power `2`.
@paper: docs/opn_formalization_preprint.tex
@sha256: a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac
@quote: "An odd perfect number $n$ is \emph{in Euler form} if $n=p^{\alpha}m^{2}$ with $p$ prime,"
@quote: "Let $n=p^{\alpha}m^{2}$ be an odd perfect number in Euler form, that is, $p$ is prime, $p\equiv\alpha\equiv1\pmod 4$ and $\gcd(p,m)=1$. Then it is not the case that every prime $q\mid m$ divides $n$ to the exact power $2$." -/
def paper_claim_steuerwald : Prop :=
  ∀ n p α m : ℕ, Odd n → 0 < n → ∑ d ∈ n.divisors, d = 2 * n →
    p.Prime → Nat.ModEq 4 p 1 → Nat.ModEq 4 α 1 → Nat.Coprime p m → n = p ^ α * m ^ 2 →
      ¬ (∀ q : ℕ, q.Prime → q ∣ m → padicValNat q n = 2)

/-- Theorem `thm:steuerwald1937`: no odd perfect number is `p ^ α * q₁ ^ 2 * ⋯ * q_k ^ 2` with
`p` prime, `p ≡ α ≡ 1 (mod 4)` and `q₁, …, q_k` distinct odd primes different from `p` (the finite
set `Q` of the `q_i`).
@paper: docs/opn_formalization_preprint.tex
@sha256: a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac
@quote: "No odd perfect number has the form $p^{\alpha}q_1^{2}\cdots q_k^{2}$ with $p$ prime, $p\equiv\alpha\equiv1\pmod 4$ and $q_1,\dots,q_k$ distinct odd primes different from $p$." -/
def paper_claim_steuerwald1937 : Prop :=
  ∀ (n p α : ℕ) (Q : Finset ℕ), Odd n → 0 < n → ∑ d ∈ n.divisors, d = 2 * n →
    p.Prime → Nat.ModEq 4 p 1 → Nat.ModEq 4 α 1 → p ∉ Q → (∀ q ∈ Q, q.Prime ∧ q % 2 = 1) →
      n = p ^ α * ∏ q ∈ Q, q ^ 2 → False

/-- Corollary `cor:fourth`: every odd perfect number is divisible by `q ^ 4` for some odd prime `q`.
@paper: docs/opn_formalization_preprint.tex
@sha256: a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac
@quote: "Every odd perfect number is divisible by $q^{4}$ for some odd prime $q$." -/
def paper_claim_fourth : Prop :=
  ∀ n : ℕ, Odd n → 0 < n → ∑ d ∈ n.divisors, d = 2 * n →
    ∃ q : ℕ, q.Prime ∧ q % 2 = 1 ∧ q ^ 4 ∣ n

/-- Theorem `thm:bounded`: no natural number `n ≤ 1_000_000` is both odd and perfect
(positive with the sum of its divisors equal to `2 * n`).
@paper: docs/opn_formalization_preprint.tex
@sha256: a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac
@quote: "For every integer $n\le 1{,}000{,}000$, it is not the case that $n$ is odd and $n$ is perfect." -/
def paper_claim_bounded : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → ¬ (Odd n ∧ 0 < n ∧ ∑ d ∈ n.divisors, d = 2 * n)

/-- Corollary `cor:bounded`: no natural number `n ≤ 1_000_000` is odd, positive, and has the
sum of its positive divisors equal to `2 * n`.
@paper: docs/opn_formalization_preprint.tex
@sha256: a905503021487ba61930fe74c2786979f93488be41dcf4e4f75baed0d0e363ac
@quote: "A positive integer $n$ is \emph{perfect} if $\sigma(n)=2n$, where $\sigma(n)$ is the sum of the"
@quote: "For every integer $n\le 1{,}000{,}000$, $n$ does not satisfy the repository's predicate \lean{IsOddPerfect}." -/
def paper_claim_bounded_isoddperfect : Prop :=
  ∀ n : ℕ, n ≤ 1000000 → Odd n → 0 < n → ∑ d ∈ n.divisors, d ≠ 2 * n
-- END PAPER TRANSCRIPTION

/-! ## Helpers (not part of the lock) -/

theorem modEq_four_iff (a : ℕ) : Nat.ModEq 4 a 1 ↔ a % 4 = 1 := by
  unfold Nat.ModEq
  constructor <;> intro h <;> omega

theorem isOddPerfect_iff (n : ℕ) :
    _root_.IsOddPerfect n ↔ (Odd n ∧ 0 < n ∧ ∑ d ∈ n.divisors, d = 2 * n) := by
  unfold IsOddPerfect
  rw [ArithmeticFunction.sigma_one_apply]

theorem ne_zero_of_eq_mul_sq {n p α m : ℕ} (hpos : 0 < n) (h : n = p ^ α * m ^ 2) : m ≠ 0 := by
  rintro rfl
  have h0 : n = 0 := by rw [h]; simp
  omega

theorem cyclotomic_eval_eq (r q : ℕ) (hr : r.Prime) :
    Polynomial.eval (q : ℤ) (Polynomial.cyclotomic r ℤ) = ((∑ i ∈ Finset.range r, q ^ i : ℕ) : ℤ) := by
  haveI : Fact r.Prime := ⟨hr⟩
  rw [Polynomial.cyclotomic_prime ℤ r]
  simp [Polynomial.eval_finsetSum]

/-! ## Lock entry `cyclotomic` -/

/-- The statement of `prime_dvd_cyclotomic`. -/
def formal_claim_cyclotomic : Prop :=
  ∀ r q ℓ : ℕ, r.Prime → q.Prime → ℓ.Prime →
    (ℓ : ℤ) ∣ Polynomial.eval (q : ℤ) (Polynomial.cyclotomic r ℤ) → ℓ = r ∨ ℓ % r = 1

theorem intended_correspondence_cyclotomic : formal_claim_cyclotomic ↔ paper_claim_cyclotomic := by
  unfold formal_claim_cyclotomic paper_claim_cyclotomic
  constructor
  · intro h r q ℓ hr hq hl hd
    have h1 : (ℓ : ℤ) ∣ Polynomial.eval (q : ℤ) (Polynomial.cyclotomic r ℤ) := by
      rw [cyclotomic_eval_eq r q hr]
      exact Int.natCast_dvd_natCast.mpr hd
    rcases h r q ℓ hr hq hl h1 with h2 | h2
    · exact Or.inl h2
    · right
      show ℓ % r = 1 % r
      rw [Nat.mod_eq_of_lt hr.one_lt]
      exact h2
  · intro h r q ℓ hr hq hl hd
    rw [cyclotomic_eval_eq r q hr] at hd
    have hd' : ℓ ∣ ∑ i ∈ Finset.range r, q ^ i := by
      exact Int.natCast_dvd_natCast.mp hd
    rcases h r q ℓ hr hq hl hd' with h2 | h2
    · exact Or.inl h2
    · right
      have h3 : ℓ % r = 1 % r := h2
      rwa [Nat.mod_eq_of_lt hr.one_lt] at h3

theorem prime_dvd_cyclotomic_locked : paper_claim_cyclotomic :=
  (intended_correspondence_cyclotomic).mp
    (fun r q ℓ hr hq hl hd => _root_.prime_dvd_cyclotomic hr hq hl hd)

/-! ## Lock entry `euler` -/

/-- The statement of `Opn.euler_form_of_odd_perfect`. -/
def formal_claim_euler : Prop :=
  ∀ N : ℕ, _root_.IsOddPerfect N → Nonempty (_root_.EulerForm N)

theorem intended_correspondence_euler : formal_claim_euler ↔ paper_claim_euler := by
  unfold formal_claim_euler paper_claim_euler
  constructor
  · intro h n hodd hpos hsum
    obtain ⟨ef⟩ := h n ((isOddPerfect_iff n).mpr ⟨hodd, hpos, hsum⟩)
    exact ⟨ef.p, ef.α, ef.m, ef.hp, (modEq_four_iff _).mpr ef.hp_mod,
      (modEq_four_iff _).mpr ef.hα_mod, ef.hcoprime, ef.hn_eq⟩
  · intro h N hperf
    obtain ⟨hodd, hpos, hsum⟩ := (isOddPerfect_iff N).mp hperf
    obtain ⟨p, α, m, hp, hp4, hα4, hcop, hN⟩ := h N hodd hpos hsum
    exact ⟨⟨p, α, m, hp, (modEq_four_iff _).mp hp4, (modEq_four_iff _).mp hα4, hcop, hN⟩⟩

theorem euler_form_of_odd_perfect_locked : paper_claim_euler :=
  (intended_correspondence_euler).mp
    (fun N hperf => Opn.euler_form_of_odd_perfect hperf)

/-! ## Lock entry `steuerwald` -/

/-- The statement of `steuerwald` (the Euler form is an explicit hypothesis). -/
def formal_claim_steuerwald : Prop :=
  ∀ n : ℕ, _root_.IsOddPerfect n → ∀ ef : _root_.EulerForm n,
    (∀ q ∈ ef.m.primeFactors, n.factorization q = 2) → False

theorem intended_correspondence_steuerwald :
    formal_claim_steuerwald ↔ paper_claim_steuerwald := by
  unfold formal_claim_steuerwald paper_claim_steuerwald
  constructor
  · intro h n p α m hodd hpos hsum hp hp4 hα4 hcop hn hall
    refine h n ((isOddPerfect_iff n).mpr ⟨hodd, hpos, hsum⟩)
      ⟨p, α, m, hp, (modEq_four_iff _).mp hp4, (modEq_four_iff _).mp hα4, hcop, hn⟩ ?_
    intro q hq
    obtain ⟨hqp, hqd, -⟩ := Nat.mem_primeFactors.mp hq
    rw [Nat.factorization_def n hqp]
    exact hall q hqp hqd
  · intro h n hperf ef heq
    obtain ⟨hodd, hpos, hsum⟩ := (isOddPerfect_iff n).mp hperf
    have hm0 : ef.m ≠ 0 := ne_zero_of_eq_mul_sq hpos ef.hn_eq
    refine h n ef.p ef.α ef.m hodd hpos hsum ef.hp ((modEq_four_iff _).mpr ef.hp_mod)
      ((modEq_four_iff _).mpr ef.hα_mod) ef.hcoprime ef.hn_eq (fun q hqp hqd => ?_)
    rw [← Nat.factorization_def n hqp]
    exact heq q (Nat.mem_primeFactors.mpr ⟨hqp, hqd, hm0⟩)

theorem steuerwald_locked : paper_claim_steuerwald :=
  (intended_correspondence_steuerwald).mp
    (fun n hperf ef heq => _root_.steuerwald hperf ef heq)

/-! ## Lock entry `steuerwald1937` -/

/-- The statement of `Opn.steuerwald_1937`. -/
def formal_claim_steuerwald1937 : Prop :=
  ∀ N : ℕ, _root_.IsOddPerfect N → Opn.SteuerwaldForm N → False

theorem intended_correspondence_steuerwald1937 :
    formal_claim_steuerwald1937 ↔ paper_claim_steuerwald1937 := by
  unfold formal_claim_steuerwald1937 paper_claim_steuerwald1937
  constructor
  · intro h n p α Q hodd hpos hsum hp hp4 hα4 hpQ hQ hn
    exact h n ((isOddPerfect_iff n).mpr ⟨hodd, hpos, hsum⟩)
      ⟨p, α, Q, hp, (modEq_four_iff _).mp hp4, (modEq_four_iff _).mp hα4, hpQ,
        fun q hq => (hQ q hq).1, fun q hq => Nat.odd_iff.mpr (hQ q hq).2, hn⟩
  · intro h N hperf sf
    obtain ⟨hodd, hpos, hsum⟩ := (isOddPerfect_iff N).mp hperf
    exact h N sf.p sf.α sf.qs hodd hpos hsum sf.hp ((modEq_four_iff _).mpr sf.hp_mod)
      ((modEq_four_iff _).mpr sf.hα_mod) sf.hp_not_mem
      (fun q hq => ⟨sf.hqs_prime q hq, Nat.odd_iff.mp (sf.hqs_odd q hq)⟩) sf.hN

theorem steuerwald_1937_locked : paper_claim_steuerwald1937 :=
  (intended_correspondence_steuerwald1937).mp
    (fun N hperf hform => Opn.steuerwald_1937 hperf hform)

/-! ## Lock entry `fourth` -/

/-- The statement of `Opn.exists_prime_pow_four_dvd_of_odd_perfect`. -/
def formal_claim_fourth : Prop :=
  ∀ N : ℕ, _root_.IsOddPerfect N → ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ q ^ 4 ∣ N

theorem intended_correspondence_fourth : formal_claim_fourth ↔ paper_claim_fourth := by
  unfold formal_claim_fourth paper_claim_fourth
  constructor
  · intro h n hodd hpos hsum
    obtain ⟨q, hq, hqo, hqd⟩ := h n ((isOddPerfect_iff n).mpr ⟨hodd, hpos, hsum⟩)
    exact ⟨q, hq, Nat.odd_iff.mp hqo, hqd⟩
  · intro h N hperf
    obtain ⟨hodd, hpos, hsum⟩ := (isOddPerfect_iff N).mp hperf
    obtain ⟨q, hq, hqo, hqd⟩ := h N hodd hpos hsum
    exact ⟨q, hq, Nat.odd_iff.mpr hqo, hqd⟩

theorem exists_prime_pow_four_dvd_of_odd_perfect_locked : paper_claim_fourth :=
  (intended_correspondence_fourth).mp
    (fun N hperf => Opn.exists_prime_pow_four_dvd_of_odd_perfect hperf)

/-! ## Lock entry `bounded` -/

/-- The statement of `Opn.no_odd_perfect_le_1000000`. -/
def formal_claim_bounded : Prop :=
  ∀ n ≤ 1000000, ¬ (Odd n ∧ n.Perfect)

theorem intended_correspondence_bounded : formal_claim_bounded ↔ paper_claim_bounded := by
  unfold formal_claim_bounded paper_claim_bounded
  constructor
  · intro h n hn ⟨hodd, hpos, hsum⟩
    exact h n hn ⟨hodd, (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mpr hsum⟩
  · intro h n hn ⟨hodd, hperf⟩
    have hpos : 0 < n := hperf.2
    exact h n hn ⟨hodd, hpos, (Nat.perfect_iff_sum_divisors_eq_two_mul hpos).mp hperf⟩

theorem no_odd_perfect_le_1000000_locked : paper_claim_bounded :=
  (intended_correspondence_bounded).mp
    (fun n hn h => Opn.no_odd_perfect_le_1000000 n hn h)

/-! ## Lock entry `bounded_isoddperfect` -/

/-- The statement of `Opn.not_isOddPerfect_le_1000000`. -/
def formal_claim_bounded_isoddperfect : Prop :=
  ∀ n ≤ 1000000, ¬ _root_.IsOddPerfect n

theorem intended_correspondence_bounded_isoddperfect :
    formal_claim_bounded_isoddperfect ↔ paper_claim_bounded_isoddperfect := by
  unfold formal_claim_bounded_isoddperfect paper_claim_bounded_isoddperfect
  constructor
  · intro h n hn hodd hpos hsum
    exact h n hn ((isOddPerfect_iff n).mpr ⟨hodd, hpos, hsum⟩)
  · intro h n hn hperf
    obtain ⟨hodd, hpos, hsum⟩ := (isOddPerfect_iff n).mp hperf
    exact h n hn hodd hpos hsum

theorem not_isOddPerfect_le_1000000_locked : paper_claim_bounded_isoddperfect :=
  (intended_correspondence_bounded_isoddperfect).mp
    (fun n hn h => Opn.not_isOddPerfect_le_1000000 n hn h)

end Opn.Semantics
