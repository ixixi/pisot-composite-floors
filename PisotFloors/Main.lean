module

public import PisotFloors.Orbit

public section
namespace PisotFloors

/-- Infinitely many composite integer parts along the iterates of cubing,
when some nonreal proper conjugate has maximal modulus among proper conjugates. -/
theorem pisot_composite (a : ℝ) (ha : 1 < a) (hi : IsIntegral ℤ a)
    (hpisot : ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ < 1)
    (hdom : ∃ z : ℂ, IsConjRoot ℚ (a:ℂ) z ∧ z.im ≠ 0 ∧
      ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ ≤ ‖z‖) :
    {j : ℕ | 1 ≤ j ∧ 1 < ⌊a ^ (3 ^ j : ℕ)⌋₊ ∧ ¬ Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊}.Infinite := by
  have data := (Pisot.mk ha hi hpisot).orbit_data
  have signs := data.visits hdom
  exact composite_of_signs ha data.laws data.close (fun n => (signs n).1) (fun n => (signs n).2)

end PisotFloors
