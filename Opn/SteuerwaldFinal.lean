/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# Opn.SteuerwaldFinal

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn.Steuerwald

theorem not_dvd_sigma_prime_pow {p α : ℕ} (hp : Nat.Prime p) :
    ¬ (p ∣ σ 1 (p ^ α)) := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
  intro h
  have h1 : p ∣ ∑ k ∈ Finset.range α, p ^ (k + 1) :=
    Finset.dvd_sum (fun k _ => dvd_pow_self p (Nat.succ_ne_zero k))
  rw [pow_zero] at h
  exact hp.one_lt.ne' (Nat.dvd_one.mp ((Nat.dvd_add_right h1).mp h))

end Opn.Steuerwald
