/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import Opn.Basic

/-!
# Opn.SteuerwaldWiring

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn

/-- An odd number `N = p ^ α * ∏_{q ∈ qs} q ^ 2` in Euler form with every ordinary prime to the
exponent exactly `2` (`qs` the finite set of ordinary primes). -/
structure SteuerwaldForm (N : ℕ) where
  (p α : ℕ)
  (qs : Finset ℕ)
  hp : Nat.Prime p
  hp_mod : p % 4 = 1
  hα_mod : α % 4 = 1
  hp_not_mem : p ∉ qs
  hqs_prime : ∀ q ∈ qs, Nat.Prime q
  hqs_odd : ∀ q ∈ qs, Odd q
  hN : N = p ^ α * ∏ q ∈ qs, q ^ 2

/-- For an ordinary prime `q ∈ qs`, the exponent of `q` in `p ^ α * ∏ q ^ 2` is exactly `2`. -/
theorem factorization_eq_two_of_mem {N p α : ℕ} {qs : Finset ℕ} (hp : p.Prime)
    (hqp : ∀ q ∈ qs, q.Prime) (hpn : p ∉ qs) (hN : N = p ^ α * ∏ q ∈ qs, q ^ 2)
    {q : ℕ} (hq : q ∈ qs) : N.factorization q = 2 := by
  have hq_prime := hqp q hq
  have hqp' : q ≠ p := fun h => hpn (by rwa [h] at hq)
  have hmpe : q ^ 2 * ∏ x ∈ qs.erase q, x ^ 2 = ∏ x ∈ qs, x ^ 2 :=
    Finset.mul_prod_erase qs (fun x => x ^ 2) hq
  have hN' : N = q ^ 2 * (p ^ α * ∏ x ∈ qs.erase q, x ^ 2) := by
    rw [hN, ← hmpe]
    ring
  have hnd : ¬ q ∣ p ^ α * ∏ x ∈ qs.erase q, x ^ 2 := by
    intro hd
    rcases (Nat.Prime.dvd_mul hq_prime).mp hd with h | h
    · exact hqp' ((Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow h))
    · obtain ⟨x, hx, hqx⟩ := (hq_prime.prime.dvd_finsetProd_iff (fun x => x ^ 2)).mp h
      have hxq := Finset.mem_erase.mp hx
      have := (Nat.prime_dvd_prime_iff_eq hq_prime (hqp x hxq.2)).mp
        (hq_prime.dvd_of_dvd_pow hqx)
      exact hxq.1 this.symm
  have hR0 : p ^ α * ∏ x ∈ qs.erase q, x ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hp.ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun x hx =>
        pow_ne_zero _ (hqp x (Finset.mem_erase.mp hx).2).ne_zero)
  rw [hN', Nat.factorization_mul (pow_ne_zero _ hq_prime.ne_zero) hR0, Finsupp.add_apply,
    hq_prime.factorization_pow, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnd]

/-- **Steuerwald's Theorem (1937):**
    No odd perfect number can have all ordinary prime exponents equal to 2.
    (Existence of an odd perfect number remains open.) -/
theorem steuerwald_1937 {N : ℕ} (hperf : IsOddPerfect N) (hform : SteuerwaldForm N) :
    False := by
  obtain ⟨p, α, qs, hp, hp4, hα4, hpn, hqp, hqo, hN⟩ := hform
  obtain ⟨m, hm⟩ : ∃ m, m = ∏ q ∈ qs, q := ⟨_, rfl⟩
  have hm0 : m ≠ 0 := by
    rw [hm]
    exact Finset.prod_ne_zero_iff.mpr fun q hq => (hqp q hq).ne_zero
  have hN2 : N = p ^ α * m ^ 2 := by
    rw [hN, hm, ← Finset.prod_pow]
  have hcop : Nat.Coprime p m := by
    rw [hm, Nat.Prime.coprime_iff_not_dvd hp]
    intro hd
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q)).mp hd
    have := (Nat.prime_dvd_prime_iff_eq hp (hqp q hq)).mp hpq
    exact hpn (by rwa [this])
  have hprim : m.primeFactors = qs := by
    rw [hm]
    exact Nat.primeFactors_prod hqp
  refine steuerwald hperf ⟨p, α, m, hp, hp4, hα4, hcop, hN2⟩ ?_
  intro q hq
  have hq' : q ∈ qs := by
    rw [← hprim]
    exact hq
  exact factorization_eq_two_of_mem hp hqp hpn hN hq'

/-- **Corollary of Steuerwald's Theorem (1937):** any odd perfect number `n` in Euler form
`n = p ^ α * m ^ 2` has an ordinary prime `q ∣ m` with `q ^ 2 ∣ m` (equivalently `q ^ 4 ∣ n`).
(Existence of an odd perfect number remains open.) -/
theorem exists_ordinary_exponent_ge_two_of_odd_perfect
    {n : ℕ} (hperf : IsOddPerfect n) (ef : EulerForm n) :
    ∃ q ∈ ef.m.primeFactors, 2 ≤ ef.m.factorization q := by
  by_contra hcon
  push_neg at hcon
  have hm0 : ef.m ≠ 0 := by
    intro h0
    have h := ef.hn_eq
    rw [h0] at h
    simp at h
    have := hperf.2.1
    omega
  apply steuerwald hperf ef
  intro q hq
  have hqm := Nat.mem_primeFactors.mp hq
  have hge : 0 < ef.m.factorization q :=
    Nat.Prime.factorization_pos_of_dvd hqm.1 hm0 hqm.2.1
  have h1 : ef.m.factorization q = 1 := by
    have := hcon q hq
    omega
  have hqp : ef.p ≠ q := by
    intro h
    have hpm : ef.p ∣ ef.m := by rw [h]; exact hqm.2.1
    exact ef.hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd ef.hcoprime hpm)
  rw [ef.hn_eq, Nat.factorization_mul (pow_ne_zero _ ef.hp.ne_zero) (pow_ne_zero _ hm0)]
  simp [Nat.factorization_pow, ef.hp.factorization, Finsupp.single_apply, hqp, h1]

end Opn
