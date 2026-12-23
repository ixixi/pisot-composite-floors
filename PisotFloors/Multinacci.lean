module

public import PisotFloors.Newton

open Polynomial Finset
@[expose] public section
noncomputable section
namespace PisotFloors

def multinacciPoly (d : ℕ) : ℤ[X] := X^d - ∑ i ∈ range d, X^i

variable {d : ℕ}

private theorem unique_pos (hd : 3 ≤ d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (ea : a^d = ∑ i ∈ range d, a^i) (eb : b^d = ∑ i ∈ range d, b^i) : a = b := by
  wlog h : a < b generalizing a b
  · exact (eq_or_lt_of_le (le_of_not_gt h)).elim Eq.symm
      (fun h' => (this hb ha eb ea h').symm)
  have lt : (∑ i ∈ range d, b^i)*a^d < (∑ i ∈ range d, a^i)*b^d := by
    rw [Finset.sum_mul,Finset.sum_mul]
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    have il := mem_range.mp hi
    have e := pow_lt_pow_left₀ h ha.le (by omega : d-i ≠ 0)
    have f := mul_lt_mul_of_pos_left e (by positivity : 0 < a^i*b^i)
    calc
      b^i*a^d = a^i*b^i*a^(d-i) := by rw [mul_right_comm,← pow_add,Nat.add_sub_of_le il.le,mul_comm]
      _ < _ := f
      _ = _ := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le il.le]
  rw [← ea,← eb,mul_comm] at lt
  exact (lt_irrefl _ lt).elim

private theorem inside (hd : 3 ≤ d) {a : ℝ} (ha : 1 < a)
    (ea : a^d = ∑ i ∈ range d, a^i) {z : ℂ} (hz : z^d = ∑ i ∈ range d, z^i)
    (hne : z ≠ (a:ℂ)) : ‖z‖ < 1 := by
  by_contra! h
  have bound : ‖z‖^d ≤ ∑ i ∈ range d, ‖z‖^i := by
    rw [← norm_pow,hz]
    simpa only [norm_pow] using norm_sum_le (range d) (fun i => z^i)
  have e : z^d * (2-z) = 1 := by
    have e := geom_sum_mul z d
    rw [← hz] at e
    linear_combination -e
  have n := congrArg norm e
  rw [norm_mul,norm_pow,norm_one] at n
  have low : 1 ≤ ‖z‖^d * (2-‖z‖) := by
    have m := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr h)
    rw [geom_sum_mul] at m
    linarith
  have hi : ‖2-z‖ ≤ 2-‖z‖ := le_of_mul_le_mul_left (n.trans_le low)
    (pow_pos (by linarith) d)
  have lo := norm_sub_norm_le (2:ℂ) z
  norm_num at lo
  have eq := hi.antisymm (by linarith)
  have s := Complex.normSq_eq_norm_sq (2-z)
  rw [eq,Complex.normSq_apply] at s
  norm_num at s
  have t := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply] at t
  have re : z.re = ‖z‖ := by linarith
  have ez : z = (‖z‖:ℂ) := Complex.ext re (by rw [Complex.ofReal_im]; nlinarith [t])
  have er : ‖z‖^d = ∑ i ∈ range d, ‖z‖^i := by
    conv at hz => lhs; rw [ez]
    conv at hz => rhs; arg 2; ext i; rw [ez]
    exact_mod_cast hz
  exact hne (ez.trans (congrArg Complex.ofReal (unique_pos hd (by linarith) (by linarith) er ea)))

private theorem simple_root (hd : 3 ≤ d) {a : ℝ} (ha : 1 < a)
    (ea : a^d = ∑ i ∈ range d, a^i) : aeval (a:ℂ) (derivative (multinacciPoly d)) ≠ 0 := by
  have h : 0 < a := by linarith
  have lt : (∑ i ∈ range d, (i:ℝ)*a^(i-1))*a < (d:ℝ)*a^(d-1)*a := by
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ d),ea,Finset.mul_sum,Finset.sum_mul]
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
    intro i hi
    have e := mem_range.mp hi
    by_cases hz : i = 0
    · simp [hz]; positivity
    rw [mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i)]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast e) (pow_pos h i)
  have hn := (sub_pos.mpr (lt_of_mul_lt_mul_right lt h.le)).ne'
  simpa [multinacciPoly,derivative_sum,derivative_X_pow] using Complex.ofReal_ne_zero.mpr hn

theorem multinacci (d : ℕ) (hd : 3 ≤ d) :
    ∃ a : ℝ, 1 < a ∧ a < 2 ∧ a^d = ∑ i ∈ range d, a^i ∧
      (∀ b : ℝ, 0 < b → b^d = ∑ i ∈ range d, b^i → b = a) ∧
      Pisot a ∧ definingPoly a = multinacciPoly d ∧ (definingPoly a).natDegree = d ∧
      traceAt a 1 = 7 ∧ CompositeProgression a := by
  let f (x : ℝ) := x^d - ∑ i ∈ range d, x^i
  have hi : 0 ∈ Set.Ioo (f 1) (f 2) := by
    constructor
    · have : (3:ℝ) ≤ d := by exact_mod_cast hd
      simp [f]; linarith
    have := geom_sum_mul (2:ℝ) d
    unfold f
    linarith
  obtain ⟨a,⟨ha,hu⟩,he⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ) ≤ 2)
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn) hi
  have ea := sub_eq_zero.mp he
  have g : (∑ i ∈ range d, (X:ℤ[X])^i).natDegree < ((X:ℤ[X])^d).natDegree := by
    rw [natDegree_X_pow]
    exact (natDegree_sum_le_of_forall_le _ _ (fun i hi => by
      rw [natDegree_X_pow]; have := mem_range.mp hi; omega : ∀ i ∈ range d,
        ((X:ℤ[X])^i).natDegree ≤ d-1)).trans_lt (by omega)
  have coeff (i : ℕ) (hi : i < d) : (multinacciPoly d).coeff i = -1 := by
    simp [multinacciPoly,coeff_X_pow,finsetSum_coeff,hi.ne,hi]
  have test : Pisot a ∧ definingPoly a = multinacciPoly d := by
    refine pisot_of_root_test ha _ ((monic_X_pow d).sub_of_left (degree_lt_degree g))
      ?_ ?_ (simple_root hd ha ea) ?_
    · rw [← coeff_zero_eq_eval_zero,coeff _ (by omega)]
      decide
    · simpa [multinacciPoly, sub_eq_zero] using congrArg Complex.ofReal ea
    intro z hz hn
    apply inside hd ha ea _ hn
    simpa [multinacciPoly, sub_eq_zero] using hz
  obtain ⟨hp,hm⟩ := test
  have deg : (definingPoly a).natDegree = d := by
    rw [hm,multinacciPoly,natDegree_sub_eq_left_of_natDegree_lt g,natDegree_X_pow]
  have tr := (hp.newton deg hd).2.2
  rw [hm,coeff _ (by omega),coeff _ (by omega),coeff _ (by omega)] at tr
  norm_num at tr
  exact ⟨a,ha,hu,ea,fun _ hb eb => unique_pos hd hb (by linarith) eb ea,
    hp,hm,deg,tr,hp.progression_mod_nine (by omega)⟩

end PisotFloors
