module

public import PisotFloors.RootTest

open Polynomial

@[expose] public section
noncomputable section
namespace PisotFloors

/-- Q_{d,A}(X) = X^(d−1)(X−2A)−A. -/
def sparsePoly (d A : ℕ) : ℤ[X] := X^(d-1) * (X - C (2*A : ℤ)) - C (A:ℤ)

variable {d A : ℕ}

theorem sparse_degree (hd : 3 ≤ d) (A : ℕ) :
    (sparsePoly d A).Monic ∧ (sparsePoly d A).natDegree = d := by
  have h := (monic_X_pow (R := ℤ) (d-1)).mul (monic_X_sub_C (2*A : ℤ))
  have e : (X^(d-1) * (X-C (2*A:ℤ))).natDegree = d := by
    rw [natDegree_mul (by exact pow_ne_zero _ X_ne_zero) (monic_X_sub_C _).ne_zero,
      natDegree_X_pow,natDegree_X_sub_C]
    omega
  refine ⟨h.sub_of_left (degree_C_le.trans_lt ?_), by rw [sparsePoly,natDegree_sub_C,e]⟩
  rw [degree_eq_natDegree h.ne_zero,e]
  exact_mod_cast (by omega : 0 < d)

theorem sparse_exists (hd : 3 ≤ d) (hA : 6 ≤ A) :
    ∃ a : ℝ, 2*A < a ∧ a < 2*A+1 ∧ a^(d-1)*(a-2*A) = A := by
  let f (x : ℝ) := x^(d-1)*(x-2*A)
  have h : (6:ℝ) ≤ A := by exact_mod_cast hA
  have hi : (A:ℝ) ∈ Set.Ioo (f (2*A)) (f (2*A+1)) := by
    dsimp [f]
    rw [sub_self,mul_zero,add_sub_cancel_left,mul_one]
    exact ⟨by linarith, lt_of_lt_of_le (by linarith : (A:ℝ) < 2*A+1)
      (le_self_pow₀ (by linarith) (by omega))⟩
  obtain ⟨a,ha,he⟩ := intermediate_value_Ioo (by linarith : (2:ℝ)*A ≤ 2*A+1)
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn) hi
  exact ⟨a,ha.1,ha.2,he⟩

private theorem outer_bound {z : ℂ} {B : ℝ} {n : ℕ} (hb : 6 ≤ B)
    (hz : z^n*(z-2*B) = B) (h : 1 ≤ ‖z‖) : B ≤ ‖z‖ := by
  have hn := congrArg norm hz
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < B)] at hn
  have t := norm_sub_norm_le (2*(B:ℂ)) z
  rw [norm_sub_rev, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 2*B)] at t
  have g : ‖z-2*B‖ ≤ B := (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ h)).trans_eq hn
  push_cast at t
  linarith

/-- A uniform contraction estimate for inverse powers on the outer roots. -/
private theorem inverse_bound {x y : ℂ} {B : ℝ} (hb : 6 ≤ B)
    (hx : B ≤ ‖x‖) (hy : B ≤ ‖y‖) (n : ℕ) :
    B * ‖x⁻¹^n - y⁻¹^n‖ ≤ ‖x-y‖ / 2 := by
  have hp : 0 < B := by linarith
  have xp := hp.trans_le hx
  have yp := hp.trans_le hy
  have ix : ‖x⁻¹‖ ≤ 1/4 := by rw [norm_inv, inv_eq_one_div]; gcongr; linarith
  have iy := inv_le_one_of_one_le₀ (show 1 ≤ ‖y‖ by linarith)
  have g : B * ‖x⁻¹-y⁻¹‖ ≤ ‖x-y‖ / 4 := by
    rw [inv_sub_inv (norm_pos_iff.mp xp) (norm_pos_iff.mp yp), norm_div, norm_mul,
      norm_sub_rev, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
    have e : 4 * B ≤ ‖x‖ * ‖y‖ := by
      nlinarith [mul_le_mul hx hy hp.le xp.le]
    nlinarith [mul_le_mul_of_nonneg_left e (norm_nonneg (x-y))]
  induction n with
  | zero => simp; positivity
  | succ n ih =>
    have p : ‖y⁻¹^n‖ ≤ 1 := by rw [norm_pow,norm_inv]; exact pow_le_one₀ (by positivity) iy
    rw [pow_succ', pow_succ', show x⁻¹*x⁻¹^n-y⁻¹*y⁻¹^n =
      x⁻¹ * (x⁻¹^n-y⁻¹^n) + (x⁻¹-y⁻¹) * y⁻¹^n by ring]
    apply le_trans (mul_le_mul_of_nonneg_left (norm_add_le _ _) hp.le)
    rw [norm_mul,norm_mul,mul_add,mul_left_comm B, ← mul_assoc B ‖x⁻¹-y⁻¹‖]
    have g₁ := mul_le_mul ix ih (by positivity) (by norm_num)
    have g₂ := mul_le_mul g p (by positivity) (by positivity)
    linarith [norm_nonneg (x-y)]

private theorem unique_outer {x y : ℂ} {B : ℝ} {n : ℕ} (hb : 6 ≤ B)
    (hx : x^n*(x-2*B) = B) (hy : y^n*(y-2*B) = B) (h : 1 ≤ ‖x‖) (k : 1 ≤ ‖y‖) :
    x = y := by
  have aux (z : ℂ) (e : z^n*(z-2*B) = B) (p : 1 ≤ ‖z‖) :
      z-2*B = B * z⁻¹^n := by
    rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _
      (norm_pos_iff.mp (by linarith : 0 < ‖z‖))), mul_comm, e]
  have d : x-y = B * (x⁻¹^n-y⁻¹^n) := by
    rw [mul_sub,← aux x hx h,← aux y hy k, sub_sub_sub_cancel_right]
  have g := inverse_bound hb (outer_bound hb hx h) (outer_bound hb hy k) n
  have f := congrArg norm d
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < B)] at f
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)] : ‖x-y‖ = 0))

theorem sparse_pisot (hd : 3 ≤ d) (hA : 6 ≤ A) {a : ℝ}
    (ha : 0 < a) (he : a^(d-1)*(a-2*A) = A) :
    Pisot a ∧ definingPoly a = sparsePoly d A := by
  have hp : (6:ℝ) ≤ A := by exact_mod_cast hA
  have gt : 2*(A:ℝ) < a := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (pow_pos ha (d-1)).le (sub_nonpos.mpr h)
    linarith
  have hc : (a:ℂ)^(d-1)*((a:ℂ)-2*((A:ℝ):ℂ)) = ((A:ℝ):ℂ) := by exact_mod_cast he
  apply pisot_of_root_test (by linarith) _ (sparse_degree hd A).1
  · simp [sparsePoly,show d-1 ≠ 0 by omega,show A ≠ 0 by omega]
  · simp [map_ofNat,sparsePoly,sub_eq_zero]
    simpa using hc
  · simp [map_ofNat,sparsePoly,derivative_mul,derivative_X_pow]
    have h : 0 < (↑(d-1 : ℕ):ℝ)*a^(d-1-1)*(a-2*A) + a^(d-1) :=
      add_pos_of_nonneg_of_pos (mul_nonneg (by positivity) (sub_nonneg.mpr gt.le)) (by positivity)
    simpa [map_ofNat] using (Complex.ofReal_ne_zero.mpr h.ne')
  intro z hz hne
  simp [map_ofNat,sparsePoly,sub_eq_zero] at hz
  apply lt_of_not_ge
  intro h
  apply hne
  refine unique_outer hp ?_ hc h ?_
  · simpa using hz
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  linarith

end PisotFloors
