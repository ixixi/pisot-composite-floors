module

public import Mathlib.Algebra.BigOperators.Field
public import PisotFloors.Dynamics
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.LinearCombination

open Filter Topology
open scoped ComplexConjugate

public section
namespace PisotFloors

/-- Lemma 3.2, including both excursions for every admissible real orbit. -/
theorem chebyshev_visits (u : ℕ → ℝ) (step : ∀ j, u (j+1) = 4 * u j ^ 3 - 3 * u j)
    (bounds : ∀ j, -1 < u j ∧ u j < 1) (re : ∀ j, u j ≠ 0) (N : ℕ) :
    (∃ j ≥ N, 1/16 < u j) ∧ ∃ j ≥ N, u j < -(1/16) := by
  refine ⟨?_, escape u step (fun j => (bounds j).2) re N⟩
  obtain ⟨j,hj,hu⟩ := escape (fun i => -u i)
    (fun i => by rw [step]; ring) (fun i => by linarith [(bounds i).1])
    (fun i => neg_ne_zero.mpr (re i)) N
  exact ⟨j,hj,show 1/16 < u j by linarith⟩

/-- Normalized real parts of the iterated cubes visit both sides, bounded
away from zero, provided no positive power is real. -/
theorem oscillation (z : ℂ) (hz : 0 < ‖z‖)
    (hn : ∀ n : ℕ, 0 < n → conj (z ^ n) ≠ z ^ n) (N : ℕ) :
    (∃ j ≥ N, 1/16 < ((z / (‖z‖:ℂ)) ^ (3 ^ j : ℕ)).re) ∧
    (∃ j ≥ N, ((z / (‖z‖:ℂ)) ^ (3 ^ j : ℕ)).re < -(1/16)) := by
  let w (j : ℕ) := (z / (‖z‖:ℂ)) ^ (3 ^ j : ℕ)
  let u (j : ℕ) := (w j).re
  have unit (j : ℕ) : (w j).re * (w j).re + (w j).im * (w j).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    simp [w, Complex.norm_real, hz.ne']
  have step (j : ℕ) : u (j+1) = 4 * u j ^ 3 - 3 * u j := by
    have he : w (j+1) = w j ^ 3 := by simp only [w, pow_succ (3:ℕ) j, pow_mul]
    simp only [u, he, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im]
    linear_combination -3 * (w j).re * unit j
  have im (j : ℕ) : (w j).im ≠ 0 := by
    rw [show w j = z ^ (3 ^ j : ℕ) / (↑(‖z‖ ^ (3 ^ j : ℕ)) : ℂ) by
      rw [Complex.ofReal_pow, ← div_pow], Complex.div_ofReal_im]
    exact div_ne_zero (mt Complex.conj_eq_iff_im.mpr (hn _ (by positivity))) (by positivity)
  have re (j : ℕ) : u j ≠ 0 := by
    intro h
    have eh : (z ^ (3 ^ j : ℕ)).re = 0 := by
      change ((z / (‖z‖:ℂ)) ^ (3 ^ j : ℕ)).re = 0 at h
      rw [div_pow, ← Complex.ofReal_pow, Complex.div_ofReal_re] at h
      exact (div_eq_zero_iff.mp h).resolve_right (by positivity)
    apply hn ((3 ^ j) * 2) (by positivity)
    rw [pow_mul, sq, Complex.conj_eq_iff_im, Complex.mul_im, eh]
    ring
  have bounds (j : ℕ) : -1 < u j ∧ u j < 1 := by
    have hu := unit j
    unfold u
    constructor <;> nlinarith [sq_pos_of_ne_zero (im j)]
  exact chebyshev_visits u step bounds re N

theorem small_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ)
    (h : ∀ i ∈ S, ‖f i‖ < 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, |(∑ i ∈ S, f i ^ (3 ^ j : ℕ)).re| < ε := by
  have ht : Tendsto (fun j : ℕ => ∑ i ∈ S, f i ^ (3 ^ j : ℕ)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (f := fun i (j : ℕ) => f i ^ (3 ^ j : ℕ))
      (a := fun _ => 0) S (fun i hi =>
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (h i hi)).comp
          (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)))
  filter_upwards [Metric.tendsto_nhds.mp ht ε hε] with j hj
  rw [dist_zero_right] at hj
  exact (Complex.abs_re_le_norm _).trans_lt hj

/-- Only a strict gap in modulus is needed for the remaining roots. -/
theorem pair_signs {ι : Type*} (T : Finset ι) (f : ι → ℂ)
    {z : ℂ} (hz : 0 < ‖z‖) (hn : ∀ n : ℕ, 0 < n → conj (z ^ n) ≠ z ^ n)
    (hT : ∀ i ∈ T, ‖f i‖ < ‖z‖) (s : ℕ → ℝ)
    (hs : ∀ j, s j = (z ^ (3 ^ j : ℕ) + (conj z) ^ (3 ^ j : ℕ) +
      ∑ i ∈ T, f i ^ (3 ^ j : ℕ)).re) (N : ℕ) :
    (∃ j ≥ N, 0 < s j) ∧ (∃ j ≥ N, s j < 0) := by
  let g := fun i => f i / (‖z‖:ℂ)
  have hg (i) (hi : i ∈ T) : ‖g i‖ < 1 := by
    simp only [g, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz]
    exact (div_lt_one hz).mpr (hT i hi)
  obtain ⟨B,hB⟩ := eventually_atTop.mp (small_sum T g hg (by norm_num : (0:ℝ) < 1/8))
  have e (j : ℕ) : s j / ‖z‖ ^ (3 ^ j : ℕ) =
      2 * ((z / (‖z‖:ℂ)) ^ (3 ^ j : ℕ)).re + (∑ i ∈ T, g i ^ (3 ^ j : ℕ)).re := by
    simp only [hs, g, div_pow, ← Finset.sum_div, ← Complex.ofReal_pow,
      Complex.div_ofReal_re, Complex.add_re, ← map_pow, Complex.conj_re]
    ring
  obtain ⟨⟨j,hj,hu⟩,⟨k,hk,hv⟩⟩ := oscillation z hz hn (max N B)
  constructor
  · refine ⟨j,by omega, (div_pos_iff_of_pos_right (pow_pos hz (3 ^ j : ℕ))).mp ?_⟩
    rw [e]
    linarith [(abs_lt.mp (hB j (by omega))).1]
  · refine ⟨k,by omega, ?_⟩
    have h : s k / ‖z‖ ^ (3 ^ k : ℕ) < 0 := by
      rw [e]
      linarith [(abs_lt.mp (hB k (by omega))).2]
    simpa using (div_lt_iff₀ (pow_pos hz (3 ^ k : ℕ))).mp h

end PisotFloors
