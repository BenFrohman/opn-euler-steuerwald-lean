/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Opn.Basic
import Opn.Euler
import Opn.SteuerwaldClose
import Opn.SteuerwaldAssembly
import Opn.SteuerwaldCore
import Opn.SteuerwaldFinal
import Opn.SteuerwaldFinite
import Opn.SteuerwaldWiring

-- Expected output for each: [propext, Classical.choice, Quot.sound] only.

/-!
# AxiomsCheck

Machine-checked Lean 4 module.
-/

#print axioms prime_dvd_cyclotomic
#print axioms steuerwald
#print axioms Opn.euler_form_of_odd_perfect
#print axioms Opn.exists_prime_pow_four_dvd_of_odd_perfect
#print axioms Opn.steuerwald_1937
#print axioms Opn.exists_ordinary_exponent_ge_two_of_odd_perfect
#print axioms Opn.steuerwald_three_in_qs_contradiction
