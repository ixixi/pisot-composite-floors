module

import PisotFloors

open PisotFloors
set_option pp.funBinderTypes true

#check pisot_composite
#print IsConjRoot
#check trace_floor
#check escape
#check trace_nine
#check common_return
#check prime_residues
#check pair_signs

#print PisotFloors.Pisot
#print PisotFloors.DominantPair
#print PisotFloors.conjugates
#print PisotFloors.traceAt
#print PisotFloors.floorAt
#print PisotFloors.OrbitData
#print PisotFloors.CompositeProgression
#print PisotFloors.parityChoice
#print PisotFloors.correction
#print PisotFloors.definingPoly
#print PisotFloors.modThree
#print PisotFloors.PowerTrace
#print PisotFloors.traceLimit
#print PisotFloors.tau
#print PisotFloors.DominantReal
#print PisotFloors.realChoice
#print PisotFloors.cubicPoly
#print PisotFloors.multinacciPoly
#print PisotFloors.quarticPoly
#print PisotFloors.sparsePoly

#check PisotFloors.Pisot.mem_conjugates
#check PisotFloors.Pisot.orbit_data
#check PisotFloors.Pisot.separation
#check PisotFloors.chebyshev_visits
#check PisotFloors.Pisot.eventual_correction
#check PisotFloors.cube_base
#check PisotFloors.cube_step
#check PisotFloors.PowerTrace.step
#check PisotFloors.PowerTrace.congr
#check PisotFloors.PowerTrace.limit
#check PisotFloors.PowerTrace.limit_eq
#check PisotFloors.powerTrace_of_roots
#check PisotFloors.Pisot.powerTrace
#check PisotFloors.return_progression
#check PisotFloors.Pisot.progression_of_return
#check PisotFloors.Pisot.no_progression_mod
#check PisotFloors.Pisot.restriction
#check PisotFloors.pisot_progression_criterion
#check PisotFloors.Pisot.progression_mod_nine
#check PisotFloors.Pisot.real_correction
#check PisotFloors.Pisot.progression_real
#check PisotFloors.pisot_of_root_test
#check PisotFloors.Pisot.newton
#check PisotFloors.totally_real_cubic
#check PisotFloors.cubic_mod_twenty_seven
#check PisotFloors.multinacci
#check PisotFloors.parity_obstruction
#check PisotFloors.sparse_pisot
#check PisotFloors.sparse_dominant
#check PisotFloors.sparse_prime_dvd
#check PisotFloors.sparse_tau_zero
#check PisotFloors.Pisot.even_often
#check PisotFloors.Pisot.dichotomy
#check PisotFloors.Pisot.trace_dvd_of_roots
#check PisotFloors.cubic_conjugates
#check PisotFloors.cubic_parity
#check PisotFloors.quartic_conjugates
#check PisotFloors.sparse_avoidance
#check PisotFloors.Pisot.power_dvd_trace
#check PisotFloors.Pisot.power_choices
#check PisotFloors.Pisot.trace_choices
#check PisotFloors.sparse_family

#print axioms PisotFloors.trace_floor
#print axioms PisotFloors.no_prime_return
#print axioms PisotFloors.two_cubes
#print axioms PisotFloors.trace_nine
#print axioms PisotFloors.reduce_sum
#print axioms PisotFloors.common_return
#print axioms PisotFloors.orbit_trace
#print axioms PisotFloors.prime_residues
#print axioms PisotFloors.composite_of_signs
#print axioms PisotFloors.escape
#print axioms PisotFloors.oscillation
#print axioms PisotFloors.pair_signs
#print axioms PisotFloors.conjugate_gap
#print axioms PisotFloors.pisot_composite
#print axioms PisotFloors.Pisot.mem_conjugates
#print axioms PisotFloors.Pisot.orbit_data
#print axioms PisotFloors.Pisot.separation
#print axioms PisotFloors.chebyshev_visits
#print axioms PisotFloors.Pisot.eventual_correction
#print axioms PisotFloors.cube_base
#print axioms PisotFloors.cube_step
#print axioms PisotFloors.PowerTrace.step
#print axioms PisotFloors.PowerTrace.congr
#print axioms PisotFloors.PowerTrace.limit
#print axioms PisotFloors.PowerTrace.limit_eq
#print axioms PisotFloors.powerTrace_of_roots
#print axioms PisotFloors.Pisot.powerTrace
#print axioms PisotFloors.return_progression
#print axioms PisotFloors.Pisot.progression_of_return
#print axioms PisotFloors.Pisot.no_progression_mod
#print axioms PisotFloors.Pisot.restriction
#print axioms PisotFloors.pisot_progression_criterion
#print axioms PisotFloors.Pisot.progression_mod_nine
#print axioms PisotFloors.Pisot.real_correction
#print axioms PisotFloors.Pisot.progression_real
#print axioms PisotFloors.pisot_of_root_test
#print axioms PisotFloors.Pisot.newton
#print axioms PisotFloors.totally_real_cubic
#print axioms PisotFloors.cubic_mod_twenty_seven
#print axioms PisotFloors.multinacci
#print axioms PisotFloors.parity_obstruction
#print axioms PisotFloors.sparse_pisot
#print axioms PisotFloors.sparse_dominant
#print axioms PisotFloors.sparse_prime_dvd
#print axioms PisotFloors.sparse_tau_zero
#print axioms PisotFloors.Pisot.even_often
#print axioms PisotFloors.Pisot.dichotomy
#print axioms PisotFloors.Pisot.trace_dvd_of_roots
#print axioms PisotFloors.cubic_conjugates
#print axioms PisotFloors.cubic_parity
#print axioms PisotFloors.quartic_conjugates
#print axioms PisotFloors.sparse_avoidance
#print axioms PisotFloors.Pisot.power_dvd_trace
#print axioms PisotFloors.Pisot.power_choices
#print axioms PisotFloors.Pisot.trace_choices
#print axioms PisotFloors.sparse_family

-- Read the conclusions with the parity choice and the progression written out.
open Filter Topology
private def progression (a : ℝ) : Prop :=
  ∃ j L : ℕ, 0 < j ∧ 0 < L ∧ ∀ᶠ r : ℕ in atTop,
    1 < ⌊a ^ (3 ^ (j + L*r) : ℕ)⌋₊ ∧ ¬ Nat.Prime ⌊a ^ (3 ^ (j + L*r) : ℕ)⌋₊

example (a : ℝ) (ha : Pisot a) :
    Tendsto (fun j => (traceAt a j : ℤ_[3])) atTop (𝓝 (tau a)) ∧
    (∀ b : ℝ, Pisot b → modThree (definingPoly a) = modThree (definingPoly b) →
      tau a = tau b) ∧
    (¬ progression a → ∃ h e : ℤ, (h = 0 ∨ h = 1) ∧ (e = -1 ∨ e = 1) ∧
      (∀ᶠ j in atTop, 1 - traceAt a j % 2 = h) ∧ tau a = (↑(h+e) : ℤ_[3]) ∧
      ((∀ᶠ j : ℕ in atTop, Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊) →
        ∀ᶠ j : ℕ in atTop, (if a ^ (3 ^ j : ℕ) < (traceAt a j : ℝ) then 1 else 0) = h)) :=
  pisot_progression_criterion a ha

example (a : ℝ) (ha : Pisot a) (hr : 3 ≤ traceAt a 1 % 9 ∧ traceAt a 1 % 9 ≤ 7) :
    progression a := ha.progression_mod_nine hr

example (a b : ℝ) (ha : Pisot a) (hb : DominantReal a b)
    (ht : tau a - (realChoice b : ℤ_[3]) ≠ -1 ∧ tau a - (realChoice b : ℤ_[3]) ≠ 1) :
    progression a := ha.progression_real hb ht

example (d A : ℕ) (hd : 3 ≤ d) (hA : 1 ≤ A) :
    ∃ a : ℝ, 2*A < a ∧ a < 2*A+1 ∧ a^(d-1)*(a-2*A) = A ∧
      (∀ b : ℝ, 0 < b → b^(d-1)*(b-2*A) = A → b = a) ∧
      Pisot a ∧ definingPoly a = sparsePoly d A ∧ (definingPoly a).natDegree = d ∧
      DominantPair a ∧
      {j : ℕ | 1 ≤ j ∧ 1 < ⌊a ^ (3 ^ j : ℕ)⌋₊ ∧ ¬ Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊}.Infinite ∧
      (∀ j : ℕ, (A:ℤ)^(3^j/d) ∣ traceAt a j) ∧
      (∀ N : ℕ, (∃ j ≥ N, A^(3^j/d) ∣ ⌊a ^ (3 ^ j : ℕ)⌋₊) ∧
        ∃ j ≥ N, A^(3^j/d) ∣ ⌊a ^ (3 ^ j : ℕ)⌋₊ + 1) ∧
      (3 ∣ A → tau a = 0) ∧
      (2 ∣ A →
        {j : ℕ | 1 ≤ j ∧ 1 < ⌊a ^ (3 ^ j : ℕ)⌋₊ ∧
          ¬ Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊ ∧ 2 ∣ ⌊a ^ (3 ^ j : ℕ)⌋₊}.Infinite ∧
        (∀ j, 1 - traceAt a j % 2 = 1) ∧
        ∀ p : ℕ, p.Prime → p ∣ A → ∀ j : ℕ, ¬ (p:ℤ) ∣ traceAt a j - (1 - traceAt a j % 2)) :=
  sparse_family d A hd hA
