module

public import PisotFloors.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped ComplexConjugate

public section
namespace PisotFloors

variable {K : Type*} [Field K] [NumberField K]

/-- Removing all but two factors from the norm can only increase its
absolute value if we retain the distinguished root. -/
private theorem two_factors (f : K →ₐ[ℚ] ℂ) (S : Finset K) {A y : K}
    (hA : A ∈ S) (hy : y ∈ S) (hne : y ≠ A)
    (hs : ∀ x ∈ S, x ≠ A → ‖f x‖ < 1)
    (hp : ∃ t : ℤ, (t:K) = ∏ x ∈ S, x) (hn : ∀ x ∈ S, x ≠ 0) :
    1 ≤ ‖f A‖ * ‖f y‖ := by
  classical
  obtain ⟨t,ht⟩ := hp
  have ht₀ : t ≠ 0 := by
    intro h
    have h0 := Finset.prod_ne_zero_iff.mpr hn
    exact h0 (by rw [← ht,h,Int.cast_zero])
  have hprod : 1 ≤ ∏ x ∈ S, ‖f x‖ := by
    rw [← norm_prod, ← map_prod, ← ht, map_intCast, Complex.norm_intCast]
    exact_mod_cast (show (1:ℤ) ≤ |t| from Int.add_one_le_iff.mpr (abs_pos.mpr ht₀))
  have he : y ∈ S.erase A := Finset.mem_erase.mpr ⟨hne,hy⟩
  rw [← Finset.mul_prod_erase _ _ hA, ← Finset.mul_prod_erase _ _ he, ← mul_assoc] at hprod
  refine hprod.trans (mul_le_of_le_one_right (by positivity) ?_)
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun x hx =>
    (hs x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1).le

/-- Move one member of the dominant pair to the Pisot number. A second
pair of the same modulus would then have product of modulus less than one. -/
theorem conjugate_gap (f : K →ₐ[ℚ] ℂ) (S : Finset K) {A z w : K}
    (hA : A ∈ S) (hbig : 1 < ‖f A‖)
    (hs : ∀ x ∈ S, x ≠ A → ‖f x‖ < 1)
    (hp : ∃ t : ℤ, (t:K) = ∏ x ∈ S, x) (hn : ∀ x ∈ S, x ≠ 0)
    (hc : ∀ x ∈ S, ∃ y ∈ S, f y = conj (f x))
    (hw : w ∈ S) (hwz : f w = conj (f z)) (hne : w ≠ z)
    (hm : ∀ x ∈ S, x ≠ A → ‖f x‖ ≤ ‖f z‖)
    (σ : Gal(K/ℚ)) (hσ : σ z = A) (hS : ∀ x ∈ S, σ x ∈ S) :
    (∀ n : ℕ, 0 < n → conj (f z ^ n) ≠ f z ^ n) ∧
    ∀ x ∈ S, x ≠ A → x ≠ z → x ≠ w → ‖f x‖ < ‖f z‖ := by
  have hsmall (x : K) (hx : x ∈ S) (hxz : x ≠ z) : ‖f (σ x)‖ < 1 :=
    hs _ (hS x hx) (by rw [← hσ]; exact σ.injective.ne hxz)
  constructor
  · intro n hpos h
    rw [map_pow, ← hwz, ← map_pow, ← map_pow] at h
    have e := congrArg (fun x => ‖f (σ x)‖) (f.injective h)
    simp only [map_pow, hσ, norm_pow] at e
    exact (pow_lt_pow_left₀ ((hsmall w hw hne).trans hbig) (norm_nonneg _) hpos.ne').ne e
  intro x hx hnA hxz hxw
  refine (hm x hx hnA).lt_of_ne ?_
  intro he
  obtain ⟨y,hy,hyx⟩ := hc x hx
  have hyz : y ≠ z := by
    intro h
    apply hxw
    apply f.injective
    change f _ = f _
    rw [hwz, ← h, hyx, starRingEnd_self_apply]
  have e : x*y = z*w := by
    apply f.injective
    change f _ = f _
    rw [map_mul, map_mul, hyx, hwz, Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, he]
  have e' := congrArg (fun u => ‖f (σ u)‖) e
  simp only [map_mul, hσ, norm_mul] at e'
  have lower := two_factors f S hA (hS w hw) (by rw [← hσ]; exact σ.injective.ne hne)
    hs hp hn
  have upper : ‖f (σ x)‖ * ‖f (σ y)‖ < 1 :=
    (mul_le_of_le_one_right (norm_nonneg _) (hsmall y hy hyz).le).trans_lt (hsmall x hx hxz)
  exact upper.not_ge (e'.symm ▸ lower)

end PisotFloors
