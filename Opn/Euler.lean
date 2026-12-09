/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import Opn.Basic
import Opn.SteuerwaldWiring

/-!
# Opn.Euler

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn

/-- If `p ≡ 1 (mod d)` then `1 + p + ⋯ + p^(n-1) ≡ n (mod d)`. -/
lemma geom_sum_mod {p d : ℕ} (h : p % d = 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, p ^ k) % d = n % d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, h, one_pow, ← Nat.add_mod]

/-- Parity of σ₁(r^a) for an odd prime r. -/
lemma sigma_prime_pow_mod_two {r a : ℕ} (hr : Nat.Prime r) (hr_odd : r % 2 = 1) :
    σ 1 (r ^ a) % 2 = (a + 1) % 2 := by
  rw [sigma_one_apply_prime_pow hr]
  exact geom_sum_mod hr_odd (a + 1)

/-- **Euler's theorem**: every odd perfect number has the Euler form `p ^ α * m ^ 2` with `p` prime,
`p ≡ α ≡ 1 (mod 4)` and `gcd(p, m) = 1`. (The conclusion is stated as `Nonempty (EulerForm N)`
because `EulerForm N` is data.) -/
theorem euler_form_of_odd_perfect {N : ℕ} (hperf : IsOddPerfect N) :
    Nonempty (EulerForm N) := by
  obtain ⟨hodd, hpos, hsig⟩ := hperf
  have hN0 : N ≠ 0 := hpos.ne'
  have hN2 : N % 2 = 1 := Nat.odd_iff.mp hodd
  have hprod : σ 1 N = ∏ r ∈ N.primeFactors, σ 1 (r ^ N.factorization r) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hN0]
    exact Finset.prod_congr N.support_factorization (fun _ _ => rfl)
  have hNprod : N = ∏ r ∈ N.primeFactors, r ^ N.factorization r :=
    (Nat.prod_factorization_pow_eq_self hN0).symm
  have hr_odd : ∀ r ∈ N.primeFactors, r % 2 = 1 := by
    intro r hr
    have hrp := Nat.mem_primeFactors.mp hr
    rcases hrp.1.eq_two_or_odd with h | h
    · exfalso
      have h2 := hrp.2.1
      rw [h] at h2
      omega
    · exact h
  have hfac_par : ∀ r ∈ N.primeFactors,
      σ 1 (r ^ N.factorization r) % 2 = (N.factorization r + 1) % 2 :=
    fun r hr => sigma_prime_pow_mod_two (Nat.mem_primeFactors.mp hr).1 (hr_odd r hr)
  -- some prime has an odd exponent
  obtain ⟨p, hpP, hpodd⟩ : ∃ p ∈ N.primeFactors, N.factorization p % 2 = 1 := by
    by_contra hcon
    push_neg at hcon
    have hodd' : Odd (σ 1 N) := by
      rw [hprod]
      refine Finset.prod_induction (fun r => σ 1 (r ^ N.factorization r)) Odd
        (fun a b => Odd.mul) odd_one ?_
      intro r hr
      show Odd (σ 1 (r ^ N.factorization r))
      have h1 := hfac_par r hr
      have h2 := hcon r hr
      rw [Nat.odd_iff]
      omega
    rw [hsig] at hodd'
    exact (Nat.not_even_iff_odd.mpr hodd') (even_two_mul N)
  have hpp := Nat.mem_primeFactors.mp hpP
  -- all other primes have an even exponent
  have hp_even : ∀ r ∈ N.primeFactors.erase p, N.factorization r % 2 = 0 := by
    intro r hr
    obtain ⟨hrp, hrP⟩ := Finset.mem_erase.mp hr
    by_contra hne
    have hrodd : N.factorization r % 2 = 1 := by omega
    have e1 : 2 ∣ σ 1 (p ^ N.factorization p) := by
      have := hfac_par p hpP
      omega
    have e2 : 2 ∣ σ 1 (r ^ N.factorization r) := by
      have := hfac_par r hrP
      omega
    have hsplit : σ 1 N = σ 1 (p ^ N.factorization p) *
        (σ 1 (r ^ N.factorization r) *
          ∏ x ∈ (N.primeFactors.erase p).erase r, σ 1 (x ^ N.factorization x)) := by
      rw [hprod, ← Finset.mul_prod_erase N.primeFactors
        (fun x => σ 1 (x ^ N.factorization x)) hpP,
        ← Finset.mul_prod_erase (N.primeFactors.erase p)
        (fun x => σ 1 (x ^ N.factorization x)) hr]
    have h4 : 2 * 2 ∣ σ 1 N := by
      rw [hsplit]
      exact mul_dvd_mul e1 (dvd_mul_of_dvd_left e2 _)
    rw [hsig] at h4
    omega
  obtain ⟨t, ht⟩ : ∃ t, N.factorization p = 2 * t + 1 := ⟨N.factorization p / 2, by omega⟩
  obtain ⟨m, hm⟩ : ∃ m, m = ∏ r ∈ N.primeFactors.erase p, r ^ (N.factorization r / 2) :=
    ⟨_, rfl⟩
  have hNeq : N = p ^ N.factorization p * m ^ 2 := by
    calc N = ∏ r ∈ N.primeFactors, r ^ N.factorization r := hNprod
      _ = p ^ N.factorization p * ∏ r ∈ N.primeFactors.erase p, r ^ N.factorization r :=
          (Finset.mul_prod_erase N.primeFactors (fun r => r ^ N.factorization r) hpP).symm
      _ = p ^ N.factorization p * m ^ 2 := by
          rw [hm, ← Finset.prod_pow]
          congr 1
          refine Finset.prod_congr rfl (fun r hr => ?_)
          rw [← pow_mul]
          congr 1
          have := hp_even r hr
          omega
  have hcop : Nat.Coprime p m := by
    rw [hm, Nat.Prime.coprime_iff_not_dvd hpp.1]
    intro hd
    obtain ⟨r, hr, hdr⟩ :=
      (hpp.1.prime.dvd_finsetProd_iff (fun r => r ^ (N.factorization r / 2))).mp hd
    obtain ⟨hrp, hrP⟩ := Finset.mem_erase.mp hr
    have hrpr := (Nat.mem_primeFactors.mp hrP).1
    exact hrp ((Nat.prime_dvd_prime_iff_eq hpp.1 hrpr).mp (hpp.1.dvd_of_dvd_pow hdr)).symm
  -- 2-adic valuation of σ(p ^ α) is exactly 1
  have hsplit : σ 1 N = σ 1 (p ^ N.factorization p) *
      ∏ r ∈ N.primeFactors.erase p, σ 1 (r ^ N.factorization r) := by
    rw [hprod]
    exact (Finset.mul_prod_erase N.primeFactors
      (fun r => σ 1 (r ^ N.factorization r)) hpP).symm
  have hBodd : Odd (∏ r ∈ N.primeFactors.erase p, σ 1 (r ^ N.factorization r)) := by
    refine Finset.prod_induction (fun r => σ 1 (r ^ N.factorization r)) Odd
      (fun a b => Odd.mul) odd_one ?_
    intro r hr
    show Odd (σ 1 (r ^ N.factorization r))
    have h1 := hfac_par r (Finset.mem_of_mem_erase hr)
    have h2 := hp_even r hr
    rw [Nat.odd_iff]
    omega
  have hAB : σ 1 (p ^ N.factorization p) *
      (∏ r ∈ N.primeFactors.erase p, σ 1 (r ^ N.factorization r)) = 2 * N := by
    rw [← hsplit]
    exact hsig
  have hAeven : Even (σ 1 (p ^ N.factorization p)) := by
    have hev : Even (σ 1 (p ^ N.factorization p) *
        ∏ r ∈ N.primeFactors.erase p, σ 1 (r ^ N.factorization r)) := by
      rw [hAB]
      exact even_two_mul N
    exact (Nat.even_mul.mp hev).resolve_right (Nat.not_even_iff_odd.mpr hBodd)
  have hA4 : σ 1 (p ^ N.factorization p) % 4 = 2 := by
    have h2 : σ 1 (p ^ N.factorization p) % 2 = 0 := Nat.even_iff.mp hAeven
    by_contra hne
    have h4a : 4 ∣ σ 1 (p ^ N.factorization p) := by omega
    have h4 : 4 ∣ 2 * N := by
      rw [← hAB]
      exact dvd_mul_of_dvd_left h4a _
    omega
  have hp2 : p % 2 = 1 := hr_odd p hpP
  obtain ⟨hp4, hα4⟩ : p % 4 = 1 ∧ N.factorization p % 4 = 1 := by
    rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
    · refine ⟨h1, ?_⟩
      have hg := geom_sum_mod h1 (N.factorization p + 1)
      rw [← sigma_one_apply_prime_pow hpp.1] at hg
      omega
    · exfalso
      have hdvd := succ_dvd_sigma_odd_pow hpp.1 t
      rw [← ht] at hdvd
      have h4 : 4 ∣ σ 1 (p ^ N.factorization p) := dvd_trans (by omega) hdvd
      omega
  exact ⟨⟨p, N.factorization p, m, hpp.1, hp4, hα4, hcop, hNeq⟩⟩

/-- Unconditional corollary: any odd perfect number is divisible by `q ^ 4` for some odd prime `q`. -/
theorem exists_prime_pow_four_dvd_of_odd_perfect {N : ℕ} (hperf : IsOddPerfect N) :
    ∃ q : ℕ, Nat.Prime q ∧ Odd q ∧ q ^ 4 ∣ N := by
  obtain ⟨ef⟩ := euler_form_of_odd_perfect hperf
  obtain ⟨q, hq, h2⟩ := exists_ordinary_exponent_ge_two_of_odd_perfect hperf ef
  have hqm := Nat.mem_primeFactors.mp hq
  have hq2m : q ^ 2 ∣ ef.m := (hqm.1.pow_dvd_iff_le_factorization hqm.2.2).mpr h2
  have h4 : q ^ 4 ∣ N := by
    rw [ef.hn_eq]
    have hsq : (q ^ 2) ^ 2 ∣ ef.m ^ 2 := pow_dvd_pow_of_dvd hq2m 2
    rw [← pow_mul] at hsq
    exact dvd_mul_of_dvd_right hsq _
  refine ⟨q, hqm.1, ?_, h4⟩
  rcases hqm.1.eq_two_or_odd' with h | h
  · exfalso
    have h2N : 2 ∣ N := dvd_trans (by rw [h]; norm_num) h4
    have := Nat.odd_iff.mp hperf.1
    omega
  · exact h

end Opn
