module

public import PisotFloors.RootTest
public import Mathlib.Algebra.Polynomial.Reverse

open Polynomial
@[expose] public section
noncomputable section
namespace PisotFloors

/-- Newton's identities through the third power, with multiplicities. -/
private theorem newton (s : Multiset ℂ) :
    let f := (rootProduct s).reverse
    f.coeff 0 = 1 ∧ s.sum = -f.coeff 1 ∧
    (s.map (· ^ 2)).sum = f.coeff 1 ^ 2 - 2*f.coeff 2 ∧
    (s.map (· ^ 3)).sum = -(f.coeff 1 ^ 3) + 3*f.coeff 1*f.coeff 2 - 3*f.coeff 3 := by
  induction s using Multiset.induction_on with
  | empty => simp [rootProduct, reverse, reflect_one, coeff_one]
  | @cons x s ih =>
    let f := (rootProduct s).reverse
    have h : (rootProduct (x ::ₘ s)).reverse = f - C x * (X * f) := by
      have r : (X-C x).reverse = 1 - C x * X := by
        rw [reverse,natDegree_X_sub_C,reflect_sub,reflect_one_X,reflect_C,pow_one]
      rw [show rootProduct (x ::ₘ s) = (X-C x) * rootProduct s by simp [rootProduct],
        reverse_mul_of_domain,r,sub_mul,one_mul,mul_assoc]
    obtain ⟨h0,h1,h2,h3⟩ := ih
    change f.coeff 0 = 1 at h0
    change s.sum = -f.coeff 1 at h1
    change (s.map (· ^ 2)).sum = f.coeff 1 ^ 2 - 2*f.coeff 2 at h2
    change (s.map (· ^ 3)).sum = -(f.coeff 1 ^ 3) + 3*f.coeff 1*f.coeff 2 - 3*f.coeff 3 at h3
    simp only [h,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,Multiset.map_cons,
      Multiset.sum_cons,h0,h1,h2,h3]
    constructor
    · ring
    refine ⟨?_,?_,?_⟩ <;> ring

theorem Pisot.newton {a : ℝ} (ha : Pisot a) {d : ℕ} (deg : (definingPoly a).natDegree = d)
    (hd : 3 ≤ d) :
    let p := definingPoly a
    traceAt a 0 = -p.coeff (d-1) ∧
    (∑ x ∈ conjugates a, x^2) = ((p.coeff (d-1):ℂ)^2 - 2 * (p.coeff (d-2):ℂ)) ∧
    traceAt a 1 = -(p.coeff (d-1)^3) + 3*p.coeff (d-1)*p.coeff (d-2) - 3*p.coeff (d-3) := by
  have e : rootProduct (conjugates a).val = (definingPoly a).map (algebraMap ℤ ℂ) := ha.factor.symm
  obtain ⟨_,h1,h2,h3⟩ := PisotFloors.newton (conjugates a).val
  simp only [e,coeff_reverse,ha.monic.natDegree_map,deg,revAt_le (by omega : 1 ≤ d),
    revAt_le (by omega : 2 ≤ d),revAt_le hd,coeff_map,eq_intCast] at h1 h2 h3
  refine ⟨?_,h2,?_⟩
  · apply Int.cast_injective (α := ℂ)
    rw [ha.orbit_data.exact_sum, Int.cast_neg]
    rw [pow_zero]
    change ((conjugates a).val.map (· ^ (1:ℕ))).sum = _
    simpa only [pow_one,Multiset.map_id'] using h1
  · apply Int.cast_injective (α := ℂ)
    rw [ha.orbit_data.exact_sum]
    push_cast
    exact h3

end PisotFloors
