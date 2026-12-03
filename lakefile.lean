/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/
import Lake
open Lake DSL

package «opn-euler-steuerwald-lean» where
  -- add package configuration options here

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.30.0"

@[default_target]
lean_lib «Opn» where
  -- Sources live under Opn/, not a root Opn.lean
  globs := #[.submodules `Opn]
