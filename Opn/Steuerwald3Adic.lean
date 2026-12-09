/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import Opn.Basic

/-!
# Opn.Steuerwald3Adic

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn

/-- Elementary mod-3 lemma: if `q ≡ 1 (mod 3)`, then `3 ∣ 1 + q + q ^ 2` (that is, `3 ∣ Φ₃(q)`).

The hypothesis `q % 3 = 1` is necessary. An earlier version of this lemma assumed only `¬ 3 ∣ q`,
which is false for `q ≡ 2 (mod 3)`; see `not_three_dvd_phi3_two`. -/
lemma three_dvd_phi3 {q : ℕ} (hq3 : q % 3 = 1) : 3 ∣ (1 + q + q ^ 2) := by
  have h := three_dvd_of_mod_three hq3
  have e : 1 + q + q ^ 2 = q ^ 2 + q + 1 := by ring
  rw [e]
  exact h

/-- The statement `¬ 3 ∣ q → 3 ∣ 1 + q + q ^ 2` is false: `q = 2` gives `7`. -/
lemma not_three_dvd_phi3_two : ¬ 3 ∣ (1 + 2 + 2 ^ 2) := by norm_num

/-- Product over a Finset of elements each divisible by `3` is divisible by `3 ^ s.card`. -/
lemma three_pow_card_dvd_prod {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 3 ∣ f x) :
    3 ^ s.card ∣ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.prod_insert ha, pow_succ']
    exact mul_dvd_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

/-- Structure representing a hypothetical odd perfect number in Steuerwald form. -/
structure SteuerwaldCandidate where
  p : ℕ
  α : ℕ
  Q : Finset ℕ
  hp : Nat.Prime p
  hp4 : p % 4 = 1
  hα4 : α % 4 = 1
  hQ_nonempty : Q.Nonempty
  hQ_prime : ∀ q ∈ Q, Nat.Prime q
  hQ_odd : ∀ q ∈ Q, Odd q
  hp_not_mem : p ∉ Q
  h_perfect : σ 1 (p ^ α * ∏ q ∈ Q, q ^ 2) = 2 * (p ^ α * ∏ q ∈ Q, q ^ 2)

end Opn
