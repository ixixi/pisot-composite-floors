module

public import PisotFloors.Family

public section
namespace PisotFloors

open Polynomial Filter

theorem growing_moduli (a : ℝ) (ha : 1 < a) (hi : IsIntegral ℤ a)
    (hpisot : ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ < 1)
    (hdom : ∃ z : ℂ, IsConjRoot ℚ (a:ℂ) z ∧ z.im ≠ 0 ∧
      ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ ≤ ‖z‖)
    {A d : ℕ} (hA : 1 ≤ A) {R : ℤ[X]}
    (he : minpoly ℤ (a:ℂ) = X^d - C (A:ℤ) * R) :
    let F := fun j : ℕ => ⌊a ^ (3^j : ℕ)⌋₊
    (∀ᶠ j : ℕ in atTop, A^(3^j/d) ∣ F j ∨ A^(3^j/d) ∣ F j + 1) ∧
    ∀ N : ℕ, (∃ j ≥ N, A^(3^j/d) ∣ F j) ∧
      ∃ j ≥ N, A^(3^j/d) ∣ F j + 1 :=
  (Pisot.mk ha hi hpisot).power_choices hA he hdom

end PisotFloors
