module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Prime.Basic

/- The statement for Comparator only. No proof module imports this file. -/
public section
namespace PisotFloors

theorem pisot_composite (a : ℝ) (ha : 1 < a) (hi : IsIntegral ℤ a)
    (hpisot : ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ < 1)
    (hdom : ∃ z : ℂ, IsConjRoot ℚ (a:ℂ) z ∧ z.im ≠ 0 ∧
      ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ ≤ ‖z‖) :
    {j : ℕ | 1 ≤ j ∧ 1 < ⌊a ^ (3 ^ j : ℕ)⌋₊ ∧ ¬ Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊}.Infinite :=
  by sorry

end PisotFloors
