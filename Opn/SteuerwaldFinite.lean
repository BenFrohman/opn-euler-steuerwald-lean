/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import Opn.Basic

/-!
# Opn.SteuerwaldFinite

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Exact values of `σ 1 (q^2)` for small odd primes used in the Steuerwald chain. -/
lemma sigma_sq_3 : σ 1 (3 ^ 2) = 13 := by
  rw [Opn.sigma_prime_sq (by norm_num : Nat.Prime 3)] <;> norm_num

lemma sigma_sq_5 : σ 1 (5 ^ 2) = 31 := by
  rw [Opn.sigma_prime_sq (by norm_num : Nat.Prime 5)] <;> norm_num

lemma sigma_sq_7 : σ 1 (7 ^ 2) = 3 * 19 := by
  rw [Opn.sigma_prime_sq (by norm_num : Nat.Prime 7)] <;> norm_num

lemma sigma_sq_13 : σ 1 (13 ^ 2) = 3 * 61 := by
  rw [Opn.sigma_prime_sq (by norm_num : Nat.Prime 13)] <;> norm_num

lemma sigma_sq_31 : σ 1 (31 ^ 2) = 3 * 331 := by
  rw [Opn.sigma_prime_sq (by norm_num : Nat.Prime 31)] <;> norm_num

lemma sigma_sq_61 : σ 1 (61 ^ 2) = 3 * 13 * 97 := by
  rw [Opn.sigma_prime_sq (by norm_num : Nat.Prime 61)] <;> norm_num

/-- Generic odd prime divisor propagation:
    if `r` is an odd prime dividing `σ 1 N` and `σ 1 N = 2 * N`, then `r ∣ N`. -/
lemma odd_prime_dvd_of_dvd_sigma {N r : ℕ}
    (hr : Nat.Prime r) (hr_odd : r ≠ 2)
    (hN : σ 1 N = 2 * N) (hdvd : r ∣ σ 1 N) : r ∣ N := by
  rw [hN] at hdvd
  refine (hr.dvd_mul.mp hdvd).resolve_left ?_
  intro h2
  exact hr_odd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2)

/-- Numerical checks for the exact surviving tuples after prime-divisor propagation. -/
lemma tuple_bound_61_13_5 : 13 * 61 * 13 * 5 < 18 * 60 * 12 * 4 := by norm_num
lemma tuple_bound_13_7_19 : 13 * 13 * 7 * 19 < 18 * 12 * 6 * 18 := by norm_num
lemma tuple_bound_13_11_17 : 13 * 13 * 11 * 17 < 18 * 12 * 10 * 16 := by norm_num

/-- A prime power `p ^ α` with `p ≥ 3` is never perfect: `σ 1 (p ^ α) = (p ^ (α + 1) - 1) / (p - 1)`
is strictly smaller than `2 * p ^ α`. This closes the case `qs = ∅` (`N = p ^ α`). -/
theorem no_prime_pow_perfect {p α : ℕ} (hp : Nat.Prime p) (hp3 : 3 ≤ p) :
    σ 1 (p ^ α) ≠ 2 * p ^ α := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have key : ∀ n : ℕ, q * (∑ k ∈ Finset.range (n + 1), (q + 1) ^ k) + 1 = (q + 1) ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      nlinarith [ih, pow_succ (q + 1) (n + 1)]
  intro h
  rw [sigma_one_apply_prime_pow hp] at h
  have h1 := key α
  rw [h] at h1
  have h2 : (q + 1) ^ (α + 1) = (q + 1) ^ α * (q + 1) := pow_succ _ _
  have hX : 1 ≤ (q + 1) ^ α := Nat.one_le_pow _ _ (by omega)
  have hqX : (q + 1) ^ α ≤ q * (q + 1) ^ α := by
    nlinarith [Nat.mul_le_mul_right ((q + 1) ^ α) (show 1 ≤ q by omega)]
  nlinarith [h1, h2, hX, hqX]

/-- Divisibility propagation: if `σ 1 N = 2 * N` and `13 ∣ σ 1 N`, then `13 ∣ N`
(an instance of `odd_prime_dvd_of_dvd_sigma`; `13 = σ 1 (3 ^ 2)`). -/
lemma thirteen_dvd_of_three_sq_dvd {N : ℕ} (hN : σ 1 N = 2 * N)
    (h13_sig : 13 ∣ σ 1 N) : 13 ∣ N :=
  odd_prime_dvd_of_dvd_sigma (by norm_num) (by norm_num) hN h13_sig

/-- Divisibility propagation: if `σ 1 N = 2 * N` and `61 ∣ σ 1 N`, then `61 ∣ N`
(an instance of `odd_prime_dvd_of_dvd_sigma`; `σ 1 (13 ^ 2) = 3 * 61`). -/
lemma sixtyone_dvd_of_thirteen_sq_dvd {N : ℕ} (hN : σ 1 N = 2 * N)
    (h61_sig : 61 ∣ σ 1 N) : 61 ∣ N :=
  odd_prime_dvd_of_dvd_sigma (by norm_num) (by norm_num) hN h61_sig

/-- Divisibility propagation: if `σ 1 N = 2 * N` and `97 ∣ σ 1 N`, then `97 ∣ N`
(an instance of `odd_prime_dvd_of_dvd_sigma`; `σ 1 (61 ^ 2) = 3 * 13 * 97`). -/
lemma ninetyseven_dvd_of_sixtyone_sq_dvd {N : ℕ} (hN : σ 1 N = 2 * N)
    (h97_sig : 97 ∣ σ 1 N) : 97 ∣ N :=
  odd_prime_dvd_of_dvd_sigma (by norm_num) (by norm_num) hN h97_sig
