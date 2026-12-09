/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Mathlib
import Opn.Basic

/-!
# Opn.SteuerwaldCore

Machine-checked Lean 4 module.
-/

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Opn.Steuerwald

/-- Cyclotomic divisibility for Φ₃(q): a prime `r` dividing `q² + q + 1` is `3` or `≡ 1 (mod 3)`.
(The proof is the one on main: `Opn.prime_dvd_sq_add_self_add_one`.) -/
theorem prime_dvd_phi3 {q r : ℕ} (hr : Nat.Prime r) (hdvd : r ∣ q ^ 2 + q + 1) :
    r = 3 ∨ r ≡ 1 [MOD 3] := by
  rcases Opn.prime_dvd_sq_add_self_add_one hr hdvd with h | h
  · exact Or.inl h
  · right
    show r % 3 = 1 % 3
    omega

end Opn.Steuerwald
