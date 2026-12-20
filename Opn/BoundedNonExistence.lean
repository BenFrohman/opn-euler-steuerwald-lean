/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Opn.NatPerfect

/-!
# Opn.BoundedNonExistence

Kernel-checked **bounded non-existence** of odd perfect numbers up to `B = 1_000_000`, combining
the repository's formalized classical constraints:

* **Euler's theorem** (`Opn.euler_form_of_odd_and_perfect`): any odd perfect number `n` has the
  form `n = p ^ α * m ^ 2` with `p` prime, `p ≡ α ≡ 1 (mod 4)`, and `gcd(p, m) = 1`.
* **Steuerwald's theorem (1937)** (`Opn.exists_ordinary_exponent_ge_two_of_odd_and_perfect`):
  there is an odd prime `q ∣ m` with `2 ≤ m.factorization q`, hence `q ^ 2 ∣ m` and `q ^ 4 ∣ n`.
* **Divisor-sum constraint**: `(p + 1) / 2 ∣ m ^ 2` (from `p + 1 ∣ σ₁(p ^ α) ∣ 2 * p ^ α * m ^ 2`
  and `gcd(p, p + 1) = 1`), and `σ₁(p ^ α) * σ₁(m ^ 2) = 2 * p ^ α * m ^ 2`.

For `n ≤ 1_000_000`, these constraints force `m ≤ 447`, `m` odd, `q ^ 2 ∣ m` for an odd prime
`q ≤ 19`, `α ∈ {1, 5}`, and `d := (p + 1) / 2 ∣ m ^ 2`. A pure kernel reduction (`decide`, with
zero `native_decide`, zero `sorry`, and zero non-standard axioms) checks all remaining candidate
pairs and rules out every one.

**Scope**: this module proves *only* bounded non-existence for `n ≤ 1_000_000`. The existence of
an odd perfect number in general remains an open problem and is neither proved nor disproved here.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn

/-! ## Classical divisor-sum constraint `(p + 1) / 2 ∣ m ^ 2` -/

/-- For an odd perfect number in Euler form `n = p ^ α * m ^ 2`, we have
`σ₁(p ^ α) * σ₁(m ^ 2) = 2 * (p ^ α * m ^ 2)`. -/
theorem sigma_euler_form_eq {n : ℕ} (hperf : IsOddPerfect n) (ef : EulerForm n) :
    σ 1 (ef.p ^ ef.α) * σ 1 (ef.m ^ 2) = 2 * (ef.p ^ ef.α * ef.m ^ 2) := by
  have hcop : Nat.Coprime (ef.p ^ ef.α) (ef.m ^ 2) := ef.hcoprime.pow ef.α 2
  have hmul : σ 1 (ef.p ^ ef.α * ef.m ^ 2) = σ 1 (ef.p ^ ef.α) * σ 1 (ef.m ^ 2) :=
    isMultiplicative_sigma.map_mul_of_coprime hcop
  rw [← hmul, ← ef.hn_eq, hperf.2.2, ef.hn_eq]

/-- For an odd perfect number in Euler form `n = p ^ α * m ^ 2`, the odd integer `(p + 1) / 2`
divides `m ^ 2`. -/
theorem half_succ_prime_dvd_sq {n : ℕ} (hperf : IsOddPerfect n) (ef : EulerForm n) :
    (ef.p + 1) / 2 ∣ ef.m ^ 2 := by
  have hα_odd : ef.α = 2 * (ef.α / 2) + 1 := by have := ef.hα_mod; omega
  have hp1_dvd_sig : ef.p + 1 ∣ σ 1 (ef.p ^ ef.α) := by
    rw [hα_odd]
    exact succ_dvd_sigma_odd_pow ef.hp (ef.α / 2)
  have hsig_eq := sigma_euler_form_eq hperf ef
  have hp1_dvd_2n : ef.p + 1 ∣ 2 * (ef.p ^ ef.α * ef.m ^ 2) := by
    rw [← hsig_eq]
    exact dvd_mul_of_dvd_left hp1_dvd_sig _
  have hp1_eq : ef.p + 1 = 2 * ((ef.p + 1) / 2) := by have := ef.hp_mod; omega
  have hd_dvd_pm : (ef.p + 1) / 2 ∣ ef.p ^ ef.α * ef.m ^ 2 := by
    rw [hp1_eq] at hp1_dvd_2n
    exact Nat.dvd_of_mul_dvd_mul_left (by norm_num : 0 < 2) hp1_dvd_2n
  have hcop_p_p1 : Nat.Coprime ef.p (ef.p + 1) :=
    Nat.coprime_self_add_right.mpr (Nat.coprime_one_right ef.p)
  have hd_dvd_p1 : (ef.p + 1) / 2 ∣ ef.p + 1 := ⟨2, by rw [mul_comm]; exact hp1_eq⟩
  have hcop_p_d : Nat.Coprime ef.p ((ef.p + 1) / 2) :=
    hcop_p_p1.coprime_dvd_right hd_dvd_p1
  have hcop_pa_d : Nat.Coprime (ef.p ^ ef.α) ((ef.p + 1) / 2) :=
    hcop_p_d.pow_left ef.α
  exact hcop_pa_d.symm.dvd_of_dvd_mul_left hd_dvd_pm

/-! ## Structural divide-and-conquer range combinators (kernel-reducible, depth `≤ 10`) -/

/-- Structurally recursive divide-and-conquer sum of `f k` over `k ∈ [lo, lo + len)`
for `len ≤ 2 ^ depth`. -/
def sumRangeAux (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, len => if len = 1 then f lo else 0
  | d + 1, lo, len =>
    match len with
    | 0 => 0
    | 1 => f lo
    | n + 2 =>
      let half := (n + 2) / 2
      sumRangeAux f d lo half + sumRangeAux f d (lo + half) (n + 2 - half)

/-- Structurally recursive divide-and-conquer conjunction of `f k` over `k ∈ [lo, lo + len)`. -/
def allRangeAux (f : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, len => if len = 0 then true else if len = 1 then f lo else false
  | d + 1, lo, len =>
    match len with
    | 0 => true
    | 1 => f lo
    | n + 2 =>
      let half := (n + 2) / 2
      allRangeAux f d lo half && allRangeAux f d (lo + half) (n + 2 - half)

private lemma sumRangeAux_eq (f : ℕ → ℕ) (d lo len : ℕ) (hlen : len ≤ 2 ^ d) :
    sumRangeAux f d lo len = ∑ k ∈ Finset.Ico lo (lo + len), f k := by
  induction d generalizing lo len with
  | zero =>
    have : len = 0 ∨ len = 1 := by omega
    rcases this with rfl | rfl
    · simp [sumRangeAux]
    · simp [sumRangeAux, Nat.Ico_succ_singleton]
  | succ d ih =>
    match len with
    | 0 => simp [sumRangeAux]
    | 1 => simp [sumRangeAux, Nat.Ico_succ_singleton]
    | n + 2 =>
      simp only [sumRangeAux]
      set half := (n + 2) / 2
      have h1 : half ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      have h2 : n + 2 - half ≤ 2 ^ d := by
        have : 2 ^ (d + 1) = 2 * 2 ^ d := by ring
        omega
      rw [ih lo half h1, ih (lo + half) (n + 2 - half) h2]
      have hle1 : lo ≤ lo + half := by omega
      have hle2 : lo + half ≤ lo + (n + 2) := by omega
      have hadd : lo + half + (n + 2 - half) = lo + (n + 2) := by omega
      rw [hadd, Finset.sum_Ico_consecutive f hle1 hle2]

private lemma allRangeAux_sound {f : ℕ → Bool} {d lo len : ℕ}
    (h : allRangeAux f d lo len = true) {k : ℕ} (hlo : lo ≤ k) (hhi : k < lo + len) :
    f k = true := by
  induction d generalizing lo len with
  | zero =>
    simp only [allRangeAux] at h
    split at h
    · omega
    · split at h
      · have hkeq : k = lo := by omega
        rwa [hkeq]
      · exact absurd h (by decide)
  | succ d ih =>
    match len with
    | 0 => omega
    | 1 =>
      simp only [allRangeAux] at h
      have hkeq : k = lo := by omega
      rwa [hkeq]
    | n + 2 =>
      simp only [allRangeAux, Bool.and_eq_true] at h
      set half := (n + 2) / 2
      by_cases hk : k < lo + half
      · exact ih h.1 hlo hk
      · exact ih h.2 (by omega) (by omega)

/-! ## Fast `O(m)` kernel computation of `σ₁(m ^ 2)` -/

/-- Fast `O(m)` computation of `σ₁(m ^ 2)` for `0 < m ≤ 1024`. -/
def sumDivisorsSq (m : ℕ) : ℕ :=
  let m2 := m * m
  m + sumRangeAux (fun k => if m2 % k = 0 then k + m2 / k else 0) 10 1 (m - 1)

/-- Proof that `sumDivisorsSq m = σ 1 (m ^ 2)` for every `0 < m ≤ 1024`. -/
theorem sumDivisorsSq_eq {m : ℕ} (hm : 0 < m) (hm_le : m ≤ 1024) :
    sumDivisorsSq m = σ 1 (m ^ 2) := by
  rw [sumDivisorsSq, sumRangeAux_eq _ 10 1 (m - 1) (by omega), ArithmeticFunction.sigma_one_apply]
  have hm2_eq : m ^ 2 = m * m := sq m
  rw [hm2_eq]
  have hm2_pos : 0 < m * m := Nat.mul_pos hm hm
  have hm2_ne : m * m ≠ 0 := hm2_pos.ne'
  set D := (m * m).divisors
  have hm_mem : m ∈ D := Nat.mem_divisors.mpr ⟨⟨m, rfl⟩, hm2_ne⟩
  have hpart1 : ∑ d ∈ D, d = (∑ d ∈ D.filter (· < m), d) + (∑ d ∈ D.filter (¬ · < m), d) :=
    (Finset.sum_filter_add_sum_filter_not D (· < m) id).symm
  have hge_split :
      D.filter (¬ · < m) = insert m (D.filter (m < ·)) := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hd, hge⟩
      by_cases hdm : d = m
      · exact Or.inl hdm
      · exact Or.inr ⟨hd, by omega⟩
    · rintro (rfl | ⟨hd, hgt⟩)
      · exact ⟨hm_mem, by omega⟩
      · exact ⟨hd, by omega⟩
  have hm_not_gt : m ∉ D.filter (m < ·) := by simp
  have hSlt : D.filter (· < m) = (Finset.Ico 1 (1 + (m - 1))).filter (fun k => m * m % k = 0) := by
    ext k
    simp only [D, Finset.mem_filter, Nat.mem_divisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hlt⟩
      have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hd hm2_pos
      exact ⟨⟨hk_pos, by omega⟩, Nat.mod_eq_zero_of_dvd hd⟩
    · rintro ⟨⟨hk1, hkle⟩, hmod⟩
      exact ⟨⟨Nat.dvd_of_mod_eq_zero hmod, hm2_ne⟩, by omega⟩
  have hbij :
      ∑ d ∈ D.filter (m < ·), d = ∑ k ∈ D.filter (· < m), (m * m / k) := by
    symm
    refine Finset.sum_bij (fun k _ => m * m / k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [D, Finset.mem_filter, Nat.mem_divisors] at hk ⊢
      obtain ⟨⟨hd, _⟩, hlt⟩ := hk
      have hmul_eq : k * (m * m / k) = m * m := Nat.mul_div_cancel' hd
      have hgt : m < m * m / k := by
        by_contra hle
        push Not at hle
        have h1 : k * (m * m / k) < m * m :=
          calc k * (m * m / k) ≤ k * m := Nat.mul_le_mul_left k hle
            _ < m * m := Nat.mul_lt_mul_of_pos_right hlt hm
        omega
      exact ⟨⟨Nat.div_dvd_of_dvd hd, hm2_ne⟩, hgt⟩
    · intro k₁ hk₁ k₂ hk₂ heq
      dsimp only at heq
      simp only [D, Finset.mem_filter, Nat.mem_divisors] at hk₁ hk₂
      have h1 : k₁ * (m * m / k₁) = m * m := Nat.mul_div_cancel' hk₁.1.1
      have h2 : k₂ * (m * m / k₂) = m * m := Nat.mul_div_cancel' hk₂.1.1
      have hk₁_pos : 0 < k₁ := Nat.pos_of_dvd_of_pos hk₁.1.1 hm2_pos
      have hq_pos : 0 < m * m / k₁ := Nat.div_pos (Nat.le_of_dvd hm2_pos hk₁.1.1) hk₁_pos
      rw [heq] at h1
      have hq2_pos : 0 < m * m / k₂ := by rwa [← heq]
      exact Nat.eq_of_mul_eq_mul_right hq2_pos (h1.trans h2.symm)
    · intro d hd
      simp only [D, Finset.mem_filter, Nat.mem_divisors] at hd
      obtain ⟨⟨hdvd, _⟩, hgt⟩ := hd
      refine ⟨m * m / d, ?_, ?_⟩
      · simp only [D, Finset.mem_filter, Nat.mem_divisors]
        have hmul_eq : d * (m * m / d) = m * m := Nat.mul_div_cancel' hdvd
        have hlt : m * m / d < m := by
          by_contra hge
          push Not at hge
          have h1 : m * m < d * (m * m / d) :=
            calc m * m ≤ m * (m * m / d) := Nat.mul_le_mul_left m hge
              _ < d * (m * m / d) := Nat.mul_lt_mul_of_pos_right hgt (by omega)
          omega
        exact ⟨⟨Nat.div_dvd_of_dvd hdvd, hm2_ne⟩, hlt⟩
      · exact Nat.div_div_self hdvd hm2_ne
    · intro _ _
      rfl
  rw [hpart1, hge_split, Finset.sum_insert hm_not_gt, hbij, hSlt,
    ← Finset.sum_filter, Finset.sum_add_distrib]
  omega

/-! ## Computable kernel checker for bounded elimination up to `B = 1_000_000` -/

/-- Check that `p = 2 * d - 1` cannot satisfy `σ₁(p ^ α) * σ₁(m ^ 2) = 2 * p ^ α * m ^ 2`
for `α ∈ {1, 5}` when `p % 4 = 1`, `gcd(p, m) = 1`, and `p ^ α * m ^ 2 ≤ B`. -/
def candidateFails (B m m2 sm2 d : ℕ) : Bool :=
  if d < 3 then true
  else
    let p := 2 * d - 1
    if p % 4 != 1 || p * m2 > B || Nat.gcd p m != 1 then true
    else
      let ok1 := (1 + p) * sm2 != 2 * p * m2
      let p5 := p * p * p * p * p
      let ok5 :=
        if p5 * m2 > B then true
        else
          let sp5 := 1 + p + p * p + p * p * p + p * p * p * p + p5
          sp5 * sm2 != 2 * p5 * m2
      ok1 && ok5

/-- Check whether `m` is divisible by `q ^ 2` for some odd prime `q ≤ 19`. -/
def hasSmallOddPrimeSqDvd (m : ℕ) : Bool :=
  m % 9 == 0 || m % 25 == 0 || m % 49 == 0 || m % 121 == 0 ||
    m % 169 == 0 || m % 289 == 0 || m % 361 == 0

/-- Check all divisors of `m ^ 2` for a single `m`. -/
def checkM (B m : ℕ) : Bool :=
  if m % 2 = 1 && hasSmallOddPrimeSqDvd m then
    let m2 := m * m
    let sm2 := sumDivisorsSq m
    allRangeAux
      (fun k =>
        if m2 % k = 0 then
          candidateFails B m m2 sm2 k && candidateFails B m m2 sm2 (m2 / k)
        else true)
      10 1 m
  else true

private lemma candidateFails_eq_true_of_dvd {B m : ℕ} (hm : 0 < m)
    (hodd : m % 2 = 1) (hsq : hasSmallOddPrimeSqDvd m = true)
    (hchk : checkM B m = true) {d : ℕ} (hd : d ∣ m * m) :
    candidateFails B m (m * m) (sumDivisorsSq m) d = true := by
  have hm2_pos : 0 < m * m := Nat.mul_pos hm hm
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd hm2_pos
  have hall :
      allRangeAux
        (fun k =>
          if m * m % k = 0 then
            candidateFails B m (m * m) (sumDivisorsSq m) k &&
              candidateFails B m (m * m) (sumDivisorsSq m) (m * m / k)
          else true)
        10 1 m = true := by
    simpa [checkM, hodd, hsq] using hchk
  by_cases hle : d ≤ m
  · have hstep := allRangeAux_sound hall hd_pos (by omega : d < 1 + m)
    have hmod : m * m % d = 0 := Nat.mod_eq_zero_of_dvd hd
    simp only [hmod, ↓reduceIte, Bool.and_eq_true] at hstep
    exact hstep.1
  · have hgt : m < d := by omega
    set k := m * m / d
    have hk_dvd : k ∣ m * m := Nat.div_dvd_of_dvd hd
    have hmul : d * k = m * m := Nat.mul_div_cancel' hd
    have hk_pos : 0 < k := Nat.div_pos (Nat.le_of_dvd hm2_pos hd) hd_pos
    have hk_le : k ≤ m := by
      by_contra hge
      push Not at hge
      have h1 : m * m < d * k :=
        calc m * m < d * m := Nat.mul_lt_mul_of_pos_right hgt hm
          _ ≤ d * k := Nat.mul_le_mul_left d (by omega)
      omega
    have hdiv_eq : m * m / k = d := Nat.div_div_self hd hm2_pos.ne'
    have hstep := allRangeAux_sound hall hk_pos (by omega : k < 1 + m)
    have hmod : m * m % k = 0 := Nat.mod_eq_zero_of_dvd hk_dvd
    simp only [hmod, ↓reduceIte, Bool.and_eq_true] at hstep
    have h2 := hstep.2
    rwa [hdiv_eq] at h2

private lemma hasSmallOddPrimeSqDvd_of_prime_sq_dvd {m q : ℕ}
    (hq : q.Prime) (hq_odd : Odd q) (hq2 : q ^ 2 ∣ m) (hm_le : m ≤ 447) (hm_pos : 0 < m) :
    hasSmallOddPrimeSqDvd m = true := by
  have hq2_le : q ^ 2 ≤ m := Nat.le_of_dvd hm_pos hq2
  have hq_le : q ≤ 21 := by nlinarith
  have hq_ge : 3 ≤ q := by
    have := hq.two_le
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hq_cases : q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨ q = 19 := by
    have hnot : q ≠ 9 ∧ q ≠ 15 ∧ q ≠ 21 := by
      refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hq
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hmod : m % (q ^ 2) = 0 := Nat.mod_eq_zero_of_dvd hq2
  rcases hq_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (norm_num at hmod; simp [hasSmallOddPrimeSqDvd, hmod])

/-- Pure kernel verification (no `native_decide`): every Euler + Steuerwald candidate
with `m ≤ 447` and `n ≤ 1_000_000` fails the perfection equation `σ₁(p^α) σ₁(m²) = 2 p^α m²`. -/
theorem checkAllM_1000000 : allRangeAux (checkM 1000000) 10 1 447 = true := by decide

/-! ## Main bounded non-existence theorems -/

/-- **Bounded non-existence of odd perfect numbers up to `1_000_000`**: no integer `n ≤ 1_000_000`
is both odd and perfect in Mathlib's `Nat.Perfect` sense.

This is a strictly bounded elimination result up to `B = 1_000_000`, combining Euler's form,
Steuerwald's 1937 theorem (`q ^ 4 ∣ n` via `exists_ordinary_exponent_ge_two_of_odd_and_perfect`),
and `(p + 1) / 2 ∣ m ^ 2`. It is not a full disproof of odd perfect numbers. -/
theorem no_odd_perfect_le_1000000 : ∀ n ≤ 1000000, ¬ (Odd n ∧ n.Perfect) := by
  intro n hn_le ⟨hodd, hperf⟩
  have hIO : IsOddPerfect n := (isOddPerfect_iff_nat_perfect n).mpr ⟨hodd, hperf⟩
  obtain ⟨ef⟩ := euler_form_of_odd_and_perfect hodd hperf
  have hp5 : 5 ≤ ef.p := by
    have := ef.hp.two_le
    have := ef.hp_mod
    omega
  have hα1 : 1 ≤ ef.α := by
    have := ef.hα_mod
    omega
  have hm_pos : 0 < ef.m := by
    by_contra h0
    have hm0 : ef.m = 0 := by omega
    have hn0 : n = 0 := by rw [ef.hn_eq, hm0]; simp
    exact hIO.2.1.ne' hn0
  have hm_odd : Odd ef.m := by
    by_contra hne
    have hev : Even ef.m := Nat.not_odd_iff_even.mp hne
    have hne' : Even n := by
      rw [ef.hn_eq]
      exact Even.mul_left (hev.pow_of_ne_zero (by norm_num)) _
    exact (Nat.not_even_iff_odd.mpr hodd) hne'
  have hm_mod2 : ef.m % 2 = 1 := Nat.odd_iff.mp hm_odd
  have hpa_ge : ef.p ≤ ef.p ^ ef.α := Nat.le_self_pow (by omega) ef.p
  have hpm2_le : ef.p * (ef.m * ef.m) ≤ 1000000 := by
    calc ef.p * (ef.m * ef.m)
        ≤ ef.p ^ ef.α * (ef.m * ef.m) := Nat.mul_le_mul_right _ hpa_ge
      _ = n := by rw [← sq]; exact ef.hn_eq.symm
      _ ≤ 1000000 := hn_le
  have hm_le : ef.m ≤ 447 := by nlinarith
  obtain ⟨q, hq_mem, hq_exp⟩ := exists_ordinary_exponent_ge_two_of_odd_and_perfect hodd hperf ef
  have hq_prime : q.Prime := (Nat.mem_primeFactors.mp hq_mem).1
  have hq_dvd_m : q ∣ ef.m := (Nat.mem_primeFactors.mp hq_mem).2.1
  have hq_odd : Odd q := by
    rcases hq_prime.eq_two_or_odd with rfl | hq2
    · exfalso
      have : ef.m % 2 = 0 := Nat.mod_eq_zero_of_dvd hq_dvd_m
      omega
    · exact Nat.odd_iff.mpr hq2
  have hq2_dvd_m : q ^ 2 ∣ ef.m :=
    (Nat.pow_dvd_pow q hq_exp).trans (Nat.ordProj_dvd ef.m q)
  have hsq : hasSmallOddPrimeSqDvd ef.m = true :=
    hasSmallOddPrimeSqDvd_of_prime_sq_dvd hq_prime hq_odd hq2_dvd_m hm_le hm_pos
  have hchk_m : checkM 1000000 ef.m = true :=
    allRangeAux_sound checkAllM_1000000 hm_pos (by omega : ef.m < 1 + 447)
  set d := (ef.p + 1) / 2
  have hd_dvd : d ∣ ef.m * ef.m := by
    simpa [d, sq] using half_succ_prime_dvd_sq hIO ef
  have hcand : candidateFails 1000000 ef.m (ef.m * ef.m) (sumDivisorsSq ef.m) d = true :=
    candidateFails_eq_true_of_dvd hm_pos hm_mod2 hsq hchk_m hd_dvd
  have hd3 : ¬ d < 3 := by
    have := ef.hp_mod
    omega
  have hp_eq : 2 * d - 1 = ef.p := by
    have := ef.hp_mod
    omega
  have hcop_gcd : Nat.gcd ef.p ef.m = 1 := ef.hcoprime
  have hsig_eq : σ 1 (ef.p ^ ef.α) * sumDivisorsSq ef.m = 2 * ef.p ^ ef.α * (ef.m * ef.m) := by
    rw [sumDivisorsSq_eq hm_pos (by omega), ← sq, mul_assoc]
    exact sigma_euler_form_eq hIO ef
  have hq_ge3 : 3 ≤ q := by
    have := hq_prime.two_le
    obtain ⟨k, hk⟩ := hq_odd
    omega
  have hm_ge9 : 9 ≤ ef.m := by
    have hq2_le : q ^ 2 ≤ ef.m := Nat.le_of_dvd hm_pos hq2_dvd_m
    nlinarith
  have hα_cases : ef.α = 1 ∨ ef.α = 5 := by
    have hα_lt9 : ef.α < 9 := by
      by_contra hge
      push Not at hge
      have h59 : 5 ^ 9 ≤ ef.p ^ ef.α :=
        (Nat.pow_le_pow_right (by norm_num) hge).trans (Nat.pow_le_pow_left hp5 ef.α)
      have h92 : 81 ≤ ef.m * ef.m := by nlinarith
      have hbig : 5 ^ 9 * 81 ≤ n := by
        rw [ef.hn_eq, sq]
        exact Nat.mul_le_mul h59 h92
      omega
    have := ef.hα_mod
    omega
  have hnot_gt1 : ¬ (ef.p * (ef.m * ef.m) > 1000000) := by omega
  simp only [candidateFails, hd3, ↓reduceIte, hp_eq, ef.hp_mod, hcop_gcd,
    bne_self_eq_false, hnot_gt1, decide_false, Bool.false_or, Bool.false_eq_true,
    Bool.and_eq_true, bne_iff_ne] at hcand
  rcases hα_cases with hα1_eq | hα5_eq
  · have hsp1 : σ 1 (ef.p ^ ef.α) = 1 + ef.p := by
      rw [hα1_eq, sigma_one_apply_prime_pow ef.hp]
      simp [Finset.sum_range_succ]
    rw [hsp1, hα1_eq, pow_one] at hsig_eq
    exact hcand.1 hsig_eq
  · have hp5_eq : ef.p * ef.p * ef.p * ef.p * ef.p = ef.p ^ 5 := by ring
    have hp5m2_le : ef.p ^ 5 * (ef.m * ef.m) ≤ 1000000 := by
      rw [← hα5_eq, ← sq, ← ef.hn_eq]
      exact hn_le
    have hnot_gt5 : ¬ (ef.p * ef.p * ef.p * ef.p * ef.p * (ef.m * ef.m) > 1000000) := by
      rw [hp5_eq]; omega
    have hok5 := hcand.2
    simp only [hnot_gt5, ↓reduceIte, bne_iff_ne] at hok5
    have hsp5 :
        σ 1 (ef.p ^ ef.α) =
          1 + ef.p + ef.p * ef.p + ef.p * ef.p * ef.p + ef.p * ef.p * ef.p * ef.p +
            ef.p * ef.p * ef.p * ef.p * ef.p := by
      rw [hα5_eq, sigma_one_apply_prime_pow ef.hp]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one]
      ring
    rw [hsp5, hα5_eq, ← hp5_eq] at hsig_eq
    exact hok5 hsig_eq

/-- Corollary phrased with the repository's `IsOddPerfect` predicate: no integer `n ≤ 1_000_000`
satisfies `IsOddPerfect n`. -/
theorem not_isOddPerfect_le_1000000 : ∀ n ≤ 1000000, ¬ IsOddPerfect n := by
  intro n hn hIO
  exact no_odd_perfect_le_1000000 n hn ((isOddPerfect_iff_nat_perfect n).mp hIO)

end Opn
