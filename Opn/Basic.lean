/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib

/-!
# Odd perfect numbers: Euler form, cyclotomic divisibility, Steuerwald (1937)

* `prime_dvd_cyclotomic`: a prime `ℓ` dividing `Φ_r(q)` (`r` prime) is `r` or `≡ 1 (mod r)`.
* `steuerwald`: an odd perfect number `n = p^α m²` in Euler form cannot have every
  non-special prime to the exact power 2.

The Steuerwald proof follows the elementary argument (F. Petrov, MathOverflow 441971):
`(p+1)/2 ∣ n` forces `3 ∣ n`; then `13 ∣ n`, and the chains through `7, 19, 127`,
`13, 31, 331`, `7, 13, 61` or `13, 61, 97` give three distinct primes `q` with
`3 ∣ q² + q + 1 = σ(q²)`, hence `27 ∣ n`, contradicting `v₃(n) = 2`.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma
open Polynomial

def IsOddPerfect (n : ℕ) : Prop :=
  Odd n ∧ 0 < n ∧ σ 1 n = 2 * n

structure EulerForm (n : ℕ) where
  (p α m : ℕ)
  hp : Nat.Prime p
  hp_mod : p % 4 = 1
  hα_mod : α % 4 = 1
  hcoprime : Nat.Coprime p m
  hn_eq : n = p ^ α * m ^ 2

/-- Cyclotomic divisibility: primes dividing Φ_r(q) are r or ≡ 1 mod r. -/
theorem prime_dvd_cyclotomic {r q ℓ : ℕ} (hr : Nat.Prime r) (hq : Nat.Prime q)
    (hℓ : Nat.Prime ℓ) (h : (ℓ : ℤ) ∣ eval (q : ℤ) (cyclotomic r ℤ)) :
    ℓ = r ∨ ℓ % r = 1 := by
  by_cases hℓr : ℓ = r
  · exact Or.inl hℓr
  right
  haveI := Fact.mk hℓ
  haveI : NeZero ((r : ℕ) : ZMod ℓ) := ⟨by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    exact hℓr ((Nat.prime_dvd_prime_iff_eq hℓ hr).mp hdvd)⟩
  have hroot : IsRoot (cyclotomic r (ZMod ℓ)) (q : ZMod ℓ) := by
    rw [IsRoot.def, ← map_cyclotomic_int r (ZMod ℓ), eval_natCast_map, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
  have hprim : IsPrimitiveRoot (q : ZMod ℓ) r := isRoot_cyclotomic_iff.mp hroot
  have hq0 : (q : ZMod ℓ) ≠ 0 := hprim.ne_zero hr.ne_zero
  have hdvd : r ∣ ℓ - 1 := by
    rw [hprim.eq_orderOf]
    exact ZMod.orderOf_dvd_card_sub_one hq0
  have h2 := hr.two_le
  have h2' := hℓ.two_le
  have hm : 1 ≡ ℓ [MOD r] := (Nat.modEq_iff_dvd' (show 1 ≤ ℓ by omega)).mpr hdvd
  have hm' : ℓ % r = 1 % r := hm.symm
  rw [hm', Nat.mod_eq_of_lt (show 1 < r by omega)]

namespace Opn

/-- `σ` is multiplicative on coprime factors, so `σ a ∣ σ (a * b)`. -/
theorem sigma_dvd_of_coprime {a b : ℕ} (h : Nat.Coprime a b) : σ 1 a ∣ σ 1 (a * b) :=
  ⟨σ 1 b, isMultiplicative_sigma.map_mul_of_coprime h⟩

theorem sigma_prime_sq {q : ℕ} (hq : q.Prime) : σ 1 (q ^ 2) = q ^ 2 + q + 1 := by
  rw [sigma_one_apply_prime_pow hq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
  ring

theorem succ_dvd_sum_range_even (p : ℕ) :
    ∀ t : ℕ, (p + 1) ∣ ∑ k ∈ Finset.range (2 * t), p ^ k := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have e : 2 * (t + 1) = 2 * t + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
    exact dvd_add ih ⟨p ^ (2 * t), by ring⟩

theorem succ_dvd_sigma_odd_pow {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (p + 1) ∣ σ 1 (p ^ (2 * t + 1)) := by
  rw [sigma_one_apply_prime_pow hp, show 2 * t + 1 + 1 = 2 * (t + 1) by ring]
  exact succ_dvd_sum_range_even p (t + 1)

/-- A prime dividing `x² + x + 1` is `3` or `≡ 1 (mod 3)`. -/
theorem prime_dvd_sq_add_self_add_one {ℓ x : ℕ} (hℓ : ℓ.Prime) (h : ℓ ∣ x ^ 2 + x + 1) :
    ℓ = 3 ∨ ℓ % 3 = 1 := by
  by_cases h3 : ℓ = 3
  · exact Or.inl h3
  right
  haveI := Fact.mk hℓ
  have hx : (x : ZMod ℓ) ^ 2 + x + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (x ^ 2 + x + 1) ℓ).mpr h
    push_cast at this
    exact this
  have hx3 : (x : ZMod ℓ) ^ 3 = 1 := by
    linear_combination ((x : ZMod ℓ) - 1) * hx
  have hx0 : (x : ZMod ℓ) ≠ 0 := by
    intro h0
    rw [h0] at hx
    simp at hx
  have hord : orderOf (x : ZMod ℓ) = 3 := by
    have hd : orderOf (x : ZMod ℓ) ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
    rcases (Nat.dvd_prime Nat.prime_three).mp hd with h1 | h1
    · exfalso
      rw [orderOf_eq_one_iff] at h1
      rw [h1] at hx
      have h3' : ((3 : ℕ) : ZMod ℓ) = 0 := by
        push_cast
        linear_combination hx
      rw [ZMod.natCast_eq_zero_iff] at h3'
      rcases (Nat.dvd_prime Nat.prime_three).mp h3' with h4 | h4
      · exact hℓ.one_lt.ne' h4
      · exact h3 h4
    · exact h1
  have hdvd : 3 ∣ ℓ - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one hx0
  have := hℓ.two_le
  omega

theorem three_dvd_of_mod_three {q : ℕ} (h : q % 3 = 1) : 3 ∣ q ^ 2 + q + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, q = 3 * k + 1 := ⟨q / 3, by omega⟩
  exact ⟨3 * k ^ 2 + 3 * k + 1, by ring⟩

/-- Unitary divisors multiply. -/
theorem unitary_mul {n a b : ℕ} (ha : a ∣ n) (hca : Nat.Coprime a (n / a)) (hb : b ∣ n)
    (hcb : Nat.Coprime b (n / b)) (hab : Nat.Coprime a b) :
    a * b ∣ n ∧ Nat.Coprime (a * b) (n / (a * b)) := by
  have hd : a * b ∣ n := hab.mul_dvd_of_dvd_of_dvd ha hb
  have hd' : b * a ∣ n := by rwa [Nat.mul_comm] at hd
  refine ⟨hd, Nat.Coprime.mul_left ?_ ?_⟩
  · apply Nat.Coprime.coprime_dvd_right _ hca
    rw [← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd hd)
  · apply Nat.Coprime.coprime_dvd_right _ hcb
    rw [Nat.mul_comm a b, ← Nat.div_div_eq_div_mul]
    exact Nat.div_dvd_of_dvd (Nat.dvd_div_of_mul_dvd hd')

/-- `(p + 1) / 2 ∣ n` and `q² + q + 1 ∣ n` for ordinary prime factors force `3 ∣ n`. -/
theorem three_dvd_of_half_succ {n p u : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hn2 : n % 2 = 1)
    (hu2 : p + 1 = 2 * u) (hu : u ∣ n)
    (hΦ : ∀ q, q.Prime → q ∣ n → q ≠ p → q ^ 2 + q + 1 ∣ n) : 3 ∣ n := by
  have hne2 : ∀ q, q ∣ n → q ≠ 2 := by
    intro q hq h
    rw [h] at hq
    omega
  have hu1 : u ≠ 1 := by omega
  have hp1 : u.minFac.Prime := Nat.minFac_prime hu1
  have hp1u : u.minFac ∣ u := Nat.minFac_dvd u
  have hp1le : u.minFac ≤ u := Nat.minFac_le (by omega)
  generalize u.minFac = p1 at hp1 hp1u hp1le
  have hp1n : p1 ∣ n := dvd_trans hp1u hu
  have hp1p : p1 ≠ p := by omega
  have hp1two := hp1.two_le
  have hy : p1 ^ 2 + p1 + 1 ∣ n := hΦ p1 hp1 hp1n hp1p
  have hyp : p1 ^ 2 + p1 + 1 ≠ p := by
    intro hyp
    have h2u : p1 ∣ 2 * u := dvd_mul_of_dvd_right hp1u 2
    have e : 2 * u = (p1 ^ 2 + p1) + 2 := by omega
    rw [e] at h2u
    have hpp : p1 ∣ p1 ^ 2 + p1 := ⟨p1 + 1, by ring⟩
    have h2 : p1 ∣ 2 := (Nat.dvd_add_right hpp).mp h2u
    have := Nat.le_of_dvd (by norm_num) h2
    exact hne2 p1 hp1n (by omega)
  have hylt : p1 ^ 2 + p1 + 1 < p ^ 2 := by
    have h1 : (2 * p1 : ℤ) ≤ p + 1 := by exact_mod_cast (show 2 * p1 ≤ p + 1 by omega)
    have ha : (2 : ℤ) ≤ p1 := by exact_mod_cast hp1two
    have e2 : (0 : ℤ) ≤ 2 * p1 - 1 := by linarith
    have e1 : (2 * p1 - 1 : ℤ) ≤ p := by linarith
    have e3 := mul_self_le_mul_self e2 e1
    have hz : (p1 : ℤ) ^ 2 + p1 + 1 < (p : ℤ) ^ 2 := by
      nlinarith [sq_nonneg ((p1 : ℤ) - 2)]
    exact_mod_cast hz
  obtain ⟨ℓ, hℓ, hℓy, hℓp⟩ : ∃ ℓ, ℓ.Prime ∧ ℓ ∣ p1 ^ 2 + p1 + 1 ∧ ℓ ≠ p := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨k, hk⟩ : ∃ k, p1 ^ 2 + p1 + 1 = p ^ k :=
      ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) (fun hd hdy => hcon _ hd hdy)⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with h | h | h
    · subst h
      rw [pow_zero] at hk
      omega
    · subst h
      rw [pow_one] at hk
      exact hyp hk
    · have : p ^ 2 ≤ p ^ k := Nat.pow_le_pow_right hp.pos h
      omega
  have hℓn : ℓ ∣ n := dvd_trans hℓy hy
  rcases prime_dvd_sq_add_self_add_one hℓ hℓy with h | h
  · rw [← h]; exact hℓn
  · exact dvd_trans (three_dvd_of_mod_three h) (hΦ ℓ hℓ hℓn hℓp)

set_option maxHeartbeats 400000 in
/-- The finite chase: `13 ∣ n`, then three ordinary primes with `3 ∣ q² + q + 1`. -/
theorem chain_contra (n p u : ℕ) (hp : p.Prime) (hp4 : p % 4 = 1) (hp5 : 5 ≤ p)
    (hn2 : n % 2 = 1) (hu2 : p + 1 = 2 * u) (hu : u ∣ n)
    (hΦ : ∀ q, q.Prime → q ∣ n → q ≠ p → q ^ 2 + q + 1 ∣ n)
    (htriple : ∀ a b c, a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
      a ∣ n → b ∣ n → c ∣ n → a ≠ p → b ≠ p → c ≠ p →
      3 ∣ a ^ 2 + a + 1 → 3 ∣ b ^ 2 + b + 1 → 3 ∣ c ^ 2 + c + 1 → 3 ∣ n → False) : False := by
  have h3n : 3 ∣ n := three_dvd_of_half_succ hp hp5 hn2 hu2 hu hΦ
  have h3p : (3 : ℕ) ≠ p := by omega
  have h13n : 13 ∣ n := by
    have := hΦ 3 Nat.prime_three h3n h3p
    norm_num at this
    exact this
  by_cases hp13 : p = 13
  · -- `p = 13`: chain 7 → 19 → 127
    subst hp13
    have hu7 : u = 7 := by omega
    subst hu7
    have h19 : 19 ∣ n := dvd_trans (by norm_num) (hΦ 7 (by norm_num) hu (by norm_num))
    have h127 : 127 ∣ n := dvd_trans (by norm_num) (hΦ 19 (by norm_num) h19 (by norm_num))
    exact htriple 7 19 127 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hu h19 h127 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h3n
  have h13p : (13 : ℕ) ≠ p := Ne.symm hp13
  have h61 : 61 ∣ n := dvd_trans (by norm_num) (hΦ 13 (by norm_num) h13n h13p)
  by_cases hp61 : p = 61
  · -- `p = 61`: chain 31 → 331
    subst hp61
    have hu31 : u = 31 := by omega
    subst hu31
    have h331 : 331 ∣ n := dvd_trans (by norm_num) (hΦ 31 (by norm_num) hu (by norm_num))
    exact htriple 13 31 331 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h13n hu h331 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h3n
  have h61p : (61 : ℕ) ≠ p := Ne.symm hp61
  have h97 : 97 ∣ n := dvd_trans (by norm_num) (hΦ 61 (by norm_num) h61 h61p)
  by_cases hp97 : p = 97
  · -- `p = 97`: `(p + 1) / 2 = 49`, so `7 ∣ n`
    subst hp97
    have hu49 : u = 49 := by omega
    subst hu49
    have h7 : 7 ∣ n := dvd_trans (show 7 ∣ 49 by norm_num) hu
    exact htriple 7 13 61 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) h7 h13n h61 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h3n
  have h97p : (97 : ℕ) ≠ p := Ne.symm hp97
  exact htriple 13 61 97 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) h13n h61 h97 h13p h61p h97p (by norm_num) (by norm_num) (by norm_num) h3n

end Opn

open Opn in
set_option maxHeartbeats 400000 in
/-- Steuerwald 1937: no OPN with all ordinary exponents exactly 2. -/
theorem steuerwald {n : ℕ} (hn : IsOddPerfect n) (ef : EulerForm n)
    (heq : ∀ q ∈ ef.m.primeFactors, n.factorization q = 2) :
    False := by
  obtain ⟨hodd, hpos, hsig⟩ := hn
  have hp := ef.hp
  have hp4 := ef.hp_mod
  have hα4 := ef.hα_mod
  have hcop := ef.hcoprime
  have hn_eq := ef.hn_eq
  have hn0 : n ≠ 0 := hpos.ne'
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hm0 : ef.m ≠ 0 := by
    intro h0
    apply hn0
    rw [hn_eq, h0]
    simp
  have hp5 : 5 ≤ ef.p := by have := hp.two_le; omega
  -- every prime factor of `n` other than `p` has exponent exactly 2
  have hfact : ∀ q, q.Prime → q ∣ n → q ≠ ef.p → n.factorization q = 2 := by
    intro q hq hqn hqp
    apply heq q
    refine Nat.mem_primeFactors.mpr ⟨hq, ?_, hm0⟩
    rw [hn_eq] at hqn
    rcases (Nat.Prime.dvd_mul hq).mp hqn with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)) hqp
    · exact hq.dvd_of_dvd_pow h
  have hnot3 : ∀ q, q.Prime → q ∣ n → q ≠ ef.p → ¬ q ^ 3 ∣ n := by
    intro q hq hqn hqp h
    have := (hq.pow_dvd_iff_le_factorization hn0).mp h
    rw [hfact q hq hqn hqp] at this
    omega
  have hodd_dvd : ∀ d, d ∣ 2 * n → Odd d → d ∣ n := by
    intro d hd hdo
    exact Nat.Coprime.dvd_of_dvd_mul_left (Nat.coprime_two_right.mpr hdo) hd
  have hσdvd : ∀ d, d ∣ n → Nat.Coprime d (n / d) → σ 1 d ∣ 2 * n := by
    intro d hd hc
    rw [← hsig]
    calc σ 1 d ∣ σ 1 (d * (n / d)) := sigma_dvd_of_coprime hc
      _ = σ 1 n := by rw [Nat.mul_div_cancel' hd]
  have hunit : ∀ q, q.Prime → q ∣ n → q ≠ ef.p → q ^ 2 ∣ n ∧ Nat.Coprime (q ^ 2) (n / q ^ 2) := by
    intro q hq hqn hqp
    have hq2 : q ^ 2 ∣ n :=
      (hq.pow_dvd_iff_le_factorization hn0).mpr (hfact q hq hqn hqp).ge
    refine ⟨hq2, Nat.Coprime.pow_left 2 ((Nat.Prime.coprime_iff_not_dvd hq).mpr ?_)⟩
    intro hdiv
    apply hnot3 q hq hqn hqp
    have h' := Nat.mul_dvd_mul_left (q ^ 2) hdiv
    rw [Nat.mul_div_cancel' hq2] at h'
    have e : q ^ 3 = q ^ 2 * q := by ring
    rw [e]
    exact h'
  have hΦ : ∀ q, q.Prime → q ∣ n → q ≠ ef.p → q ^ 2 + q + 1 ∣ n := by
    intro q hq hqn hqp
    obtain ⟨hq2, hc⟩ := hunit q hq hqn hqp
    have h' := hσdvd _ hq2 hc
    rw [sigma_prime_sq hq] at h'
    apply hodd_dvd _ h'
    have e : q ^ 2 + q + 1 = q * (q + 1) + 1 := by ring
    rw [e]
    exact (Nat.even_mul_succ_self q).add_one
  -- three distinct ordinary primes with `3 ∣ q² + q + 1` give `27 ∣ n`
  have htriple : ∀ a b c, a.Prime → b.Prime → c.Prime → a ≠ b → a ≠ c → b ≠ c →
      a ∣ n → b ∣ n → c ∣ n → a ≠ ef.p → b ≠ ef.p → c ≠ ef.p →
      3 ∣ a ^ 2 + a + 1 → 3 ∣ b ^ 2 + b + 1 → 3 ∣ c ^ 2 + c + 1 → 3 ∣ n → False := by
    intro a b c ha hb hc hab hac hbc han hbn hcn hap hbp hcp h3a h3b h3c h3n
    obtain ⟨hA, hcA⟩ := hunit a ha han hap
    obtain ⟨hB, hcB⟩ := hunit b hb hbn hbp
    obtain ⟨hC, hcC⟩ := hunit c hc hcn hcp
    have hAB : Nat.Coprime (a ^ 2) (b ^ 2) := Nat.Coprime.pow 2 2 ((Nat.coprime_primes ha hb).mpr hab)
    have hAC : Nat.Coprime (a ^ 2) (c ^ 2) := Nat.Coprime.pow 2 2 ((Nat.coprime_primes ha hc).mpr hac)
    have hBC : Nat.Coprime (b ^ 2) (c ^ 2) := Nat.Coprime.pow 2 2 ((Nat.coprime_primes hb hc).mpr hbc)
    obtain ⟨hABd, hcAB⟩ := unitary_mul hA hcA hB hcB hAB
    have hABC : Nat.Coprime (a ^ 2 * b ^ 2) (c ^ 2) := Nat.Coprime.mul_left hAC hBC
    obtain ⟨hABCd, hcABC⟩ := unitary_mul hABd hcAB hC hcC hABC
    have hs := hσdvd _ hABCd hcABC
    rw [isMultiplicative_sigma.map_mul_of_coprime hABC,
      isMultiplicative_sigma.map_mul_of_coprime hAB,
      sigma_prime_sq ha, sigma_prime_sq hb, sigma_prime_sq hc] at hs
    have h27 : 27 ∣ (a ^ 2 + a + 1) * (b ^ 2 + b + 1) * (c ^ 2 + c + 1) := by
      obtain ⟨x, hx⟩ := h3a
      obtain ⟨y, hy⟩ := h3b
      obtain ⟨z, hz⟩ := h3c
      rw [hx, hy, hz]
      exact ⟨x * y * z, by ring⟩
    have h27n : 27 ∣ n := hodd_dvd 27 (dvd_trans h27 hs) ⟨13, by norm_num⟩
    have h3p : (3 : ℕ) ≠ ef.p := by omega
    apply hnot3 3 Nat.prime_three h3n h3p
    rw [show (3 : ℕ) ^ 3 = 27 by norm_num]
    exact h27n
  -- `(p + 1) / 2 ∣ n`
  obtain ⟨t, ht⟩ : ∃ t, ef.α = 2 * t + 1 := ⟨ef.α / 2, by omega⟩
  have hmul : σ 1 n = σ 1 (ef.p ^ ef.α) * σ 1 (ef.m ^ 2) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (Nat.Coprime.pow ef.α 2 hcop), ← hn_eq]
  have hp1σ : ef.p + 1 ∣ 2 * n := by
    rw [← hsig, hmul, ht]
    exact dvd_mul_of_dvd_left (succ_dvd_sigma_odd_pow hp t) _
  obtain ⟨u, hu2⟩ : ∃ u, ef.p + 1 = 2 * u := ⟨(ef.p + 1) / 2, by omega⟩
  have hu : u ∣ n := by
    rw [hu2] at hp1σ
    first
      | exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 2)).mp hp1σ
      | exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) hp1σ
  exact chain_contra n ef.p u hp hp4 hp5 hn2 hu2 hu hΦ htriple
