/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import Opn.Basic

/-!
# Opn.SteuerwaldAssembly

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn.Steuerwald

theorem sigma_prod_prime_sq {ι : Type*} [DecidableEq ι] (s : Finset ι) (q : ι → ℕ)
    (hq_prime : ∀ i ∈ s, Nat.Prime (q i))
    (hq_inj : Set.InjOn q s) :
    σ 1 (∏ i ∈ s, q i ^ 2) = ∏ i ∈ s, (q i ^ 2 + q i + 1) := by
  revert hq_prime hq_inj
  refine Finset.induction_on s ?_ ?_
  · intro _ _
    simp
  · intro a s ha ih hq_prime hq_inj
    have ha_prime : Nat.Prime (q a) := hq_prime a (Finset.mem_insert_self a s)
    have hs_prime : ∀ i ∈ s, Nat.Prime (q i) :=
      fun i hi => hq_prime i (Finset.mem_insert_of_mem hi)
    have hinj' : Set.InjOn q s := hq_inj.mono (by
      intro x hx
      exact Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
    have hcop : Nat.Coprime (q a ^ 2) (∏ i ∈ s, q i ^ 2) := by
      apply Nat.Coprime.pow_left 2
      rw [Nat.Prime.coprime_iff_not_dvd ha_prime]
      intro hd
      obtain ⟨i, hi, hdi⟩ := (ha_prime.prime.dvd_finsetProd_iff (fun i => q i ^ 2)).mp hd
      have heq : q a = q i :=
        (Nat.prime_dvd_prime_iff_eq ha_prime (hs_prime i hi)).mp (ha_prime.dvd_of_dvd_pow hdi)
      have hai : a = i := hq_inj (Finset.mem_coe.mpr (Finset.mem_insert_self a s))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) heq
      exact ha (hai ▸ hi)
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      isMultiplicative_sigma.map_mul_of_coprime hcop, ih hs_prime hinj',
      Opn.sigma_prime_sq ha_prime]

end Opn.Steuerwald
