/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Opn.Basic
import Opn.Euler
import Opn.NatPerfect
import Opn.BoundedNonExistence
import Opn.SteuerwaldClose
import Opn.SteuerwaldAssembly
import Opn.SteuerwaldCore
import Opn.SteuerwaldFinal
import Opn.SteuerwaldFinite
import Opn.Steuerwald3Adic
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
#print axioms Opn.three_dvd_phi3
#print axioms Opn.not_three_dvd_phi3_two
#print axioms Opn.three_pow_card_dvd_prod
#print axioms no_prime_pow_perfect
#print axioms thirteen_dvd_of_three_sq_dvd
#print axioms sixtyone_dvd_of_thirteen_sq_dvd
#print axioms ninetyseven_dvd_of_sixtyone_sq_dvd
#print axioms Opn.sigma_euler_form_eq
#print axioms Opn.half_succ_prime_dvd_sq
#print axioms Opn.sumDivisorsSq_eq
#print axioms Opn.checkAllM_1000000
#print axioms Opn.no_odd_perfect_le_1000000
#print axioms Opn.not_isOddPerfect_le_1000000
