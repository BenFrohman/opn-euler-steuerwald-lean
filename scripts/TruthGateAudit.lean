/-
Copyright (c) 2026 Benjamin Stanley Frohman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benjamin Stanley Frohman
-/

import Opn.Semantics

/-!
# TruthGateAudit

`#print axioms` of every public locked theorem and every correspondence. `scripts/verify-lock.sh`
fails unless each report is a subset of `propext`, `Classical.choice`, `Quot.sound`.
-/

#print axioms Opn.Semantics.prime_dvd_cyclotomic_locked
#print axioms Opn.Semantics.euler_form_of_odd_perfect_locked
#print axioms Opn.Semantics.steuerwald_locked
#print axioms Opn.Semantics.steuerwald_1937_locked
#print axioms Opn.Semantics.exists_prime_pow_four_dvd_of_odd_perfect_locked
#print axioms Opn.Semantics.intended_correspondence_cyclotomic
#print axioms Opn.Semantics.intended_correspondence_euler
#print axioms Opn.Semantics.intended_correspondence_steuerwald
#print axioms Opn.Semantics.intended_correspondence_steuerwald1937
#print axioms Opn.Semantics.intended_correspondence_fourth
#print axioms Opn.Semantics.no_odd_perfect_le_1000000_locked
#print axioms Opn.Semantics.not_isOddPerfect_le_1000000_locked
#print axioms Opn.Semantics.intended_correspondence_bounded
#print axioms Opn.Semantics.intended_correspondence_bounded_isoddperfect
