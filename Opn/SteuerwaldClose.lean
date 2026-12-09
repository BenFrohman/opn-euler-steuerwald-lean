/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import Opn.SteuerwaldWiring

/-!
# Opn.SteuerwaldClose

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn

/-- Steuerwald's contradiction for the branch `3 ∈ qs` (any number of further ordinary primes):
the hypotheses are those of `SteuerwaldForm` (Euler's conditions `p ≡ α ≡ 1 mod 4`, ordinary primes
odd), together with `σ N = 2 N`; the card bound on `qs.erase 3` is not needed. -/
theorem steuerwald_three_in_qs_contradiction
    {N p α : ℕ} {qs : Finset ℕ}
    (hN_eq : N = p ^ α * ∏ q ∈ qs, q ^ 2)
    (hperf : σ 1 N = 2 * N)
    (hp : Nat.Prime p) (hp_mod : p % 4 = 1) (hα_mod : α % 4 = 1) (hp_not_mem : p ∉ qs)
    (hqs_prime : ∀ q ∈ qs, Nat.Prime q) (hqs_odd : ∀ q ∈ qs, Odd q)
    (h3_mem : 3 ∈ qs)
    (hcard : (qs.erase 3).card ≤ 2) : False := by
  have hpo : Odd p := Nat.odd_iff.mpr (by omega)
  have hodd : Odd N := by
    rw [hN_eq]
    exact (hpo.pow).mul
      (Finset.prod_induction (fun q => q ^ 2) Odd (fun a b => Odd.mul) odd_one
        (fun q hq => (hqs_odd q hq).pow))
  exact steuerwald_1937 ⟨hodd, hodd.pos, hperf⟩
    ⟨p, α, qs, hp, hp_mod, hα_mod, hp_not_mem, hqs_prime, hqs_odd, hN_eq⟩

end Opn
