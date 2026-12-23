module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

public section

namespace PisotFloors

/-- A one-sided error of 1/16 still forces the normalized real parts to
hit an exceptional value. -/
theorem escape (u : ℕ → ℝ) (step : ∀ j, u (j+1) = 4 * u j ^ 3 - 3 * u j)
    (upper : ∀ j, u j < 1) (nonzero : ∀ j, u j ≠ 0)
    (N : ℕ) : ∃ j ≥ N, u j < -(1/16 : ℝ) := by
  by_contra! h
  have large (j : ℕ) (hj : N ≤ j) : 1/2 < u j := by
    by_contra! small
    have bound (k : ℕ) (hk : N ≤ k) (hk' : u k ≤ 1/2) :
        u (k+1) ≤ 1/2 ∧ 2 * |u k| ≤ |u (k+1)| := by
      rw [step, show 4 * u k ^ 3 - 3 * u k = -(u k * (3 - 4 * u k ^ 2)) by ring,
        abs_neg, abs_mul]
      have hl := h k hk
      have ha : 2 ≤ 3 - 4 * u k ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ 1/2 - u k by linarith)
          (show 0 ≤ 1/2 + u k by linarith)]
      constructor
      · nlinarith [mul_nonneg (show 0 ≤ u k + 1/16 by linarith)
          (show 0 ≤ 3 - 4 * u k ^ 2 by linarith), sq_nonneg (u k)]
      · rw [mul_comm (2 : ℝ)]
        exact mul_le_mul_of_nonneg_left (ha.trans (le_abs_self _)) (abs_nonneg _)
    have iter (m : ℕ) : u (j+m) ≤ 1/2 ∧ 2 ^ m * |u j| ≤ |u (j+m)| := by
      induction m with
      | zero => simpa using small
      | succ m ih =>
        obtain ⟨a,b⟩ := bound (j+m) (by omega) ih.1
        rw [pow_succ', mul_assoc]
        exact ⟨a, (mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0:ℝ) ≤ 2)).trans b⟩
    obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / |u j|) (by norm_num : (1:ℝ) < 2)
    have ht := (div_lt_iff₀ (abs_pos.mpr (nonzero j))).mp hm
    have hb : |u (j+m)| ≤ 1 := abs_le.mpr ⟨by linarith [h (j+m) (by omega)], (upper _).le⟩
    exact ht.not_ge ((iter m).2.trans hb)
  have iter (m : ℕ) : 2 ^ m * (1 - u N) ≤ 1 - u (N+m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', mul_assoc, ← Nat.add_assoc, step]
      have ht := large (N+m) (by omega)
      have hs : 4 * u (N+m) ^ 2 + 4 * u (N+m) - 1 ≥ 0 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr (upper (N+m)).le) hs]
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / (1 - u N)) (by norm_num : (1:ℝ) < 2)
  have ht := (div_lt_iff₀ (sub_pos.mpr (upper N))).mp hm
  linarith [iter m, large (N+m) (by omega)]

end PisotFloors
