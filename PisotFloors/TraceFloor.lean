module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.Linarith

open Filter Topology

public section

namespace PisotFloors

/-- The zero-error case belongs to the uncorrected branch. -/
theorem trace_floor {x : ℝ} {t : ℤ} (hx : 0 ≤ x) (h : |(t : ℝ) - x| < 1) :
    (↑⌊x⌋₊ : ℤ) = t - (if x < t then 1 else 0) := by
  rw [Int.natCast_floor_eq_floor hx]
  obtain ⟨l,r⟩ := abs_lt.mp h
  apply Int.floor_eq_iff.mpr
  split <;> push_cast <;> constructor <;> linarith

theorem floor_large {a : ℝ} (ha : 1 < a) (B : ℕ) :
    ∀ᶠ j : ℕ in atTop, B < ⌊a ^ (3 ^ j : ℕ)⌋₊ := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt ha).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3))
  filter_upwards [h.eventually (eventually_ge_atTop ((B+1 : ℕ) : ℝ))] with j hj
  exact Nat.le_floor hj

/-- If the same trace returns modulo 2 and modulo the earlier prime,
the later floor cannot be a larger prime. -/
theorem no_prime_return {q r : ℕ} {t s h k : ℤ}
    (hq : q.Prime) (hr : r.Prime) (hbig : 2 < q) (hlt : q < r)
    (ht : (q:ℤ) = t - h) (hs : (r:ℤ) = s - k)
    (hh : h = 0 ∨ h = 1) (hk : k = 0 ∨ k = 1)
    (h₂ : (2:ℤ) ∣ s - t) (hp : (q:ℤ) ∣ s - t) : False := by
  have oq := hq.odd_of_ne_two (by omega)
  have or' := hr.odd_of_ne_two (by omega)
  obtain ⟨i, hi⟩ := oq
  obtain ⟨l, hl⟩ := or'
  have e : (r:ℤ) = s - t + q := by omega
  have d : q ∣ r := by
    have : (q:ℤ) ∣ (r:ℤ) := e.symm ▸ dvd_add hp (dvd_refl _)
    exact_mod_cast this
  rcases (Nat.dvd_prime hr).mp d with h | h <;> omega

end PisotFloors
