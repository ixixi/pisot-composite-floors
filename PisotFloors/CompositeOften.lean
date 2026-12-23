module

public import PisotFloors.Trace
public import PisotFloors.TraceFloor

open Filter Topology

public section
namespace PisotFloors

/-- Eventually prime floors must be congruent to ±1 modulo 9. -/
theorem prime_residues {a : ℝ} (ha : 1 < a) {t : ℕ → ℤ} (hl : TraceLaws t)
    (hs : ∀ᶠ j in atTop, |(t j:ℝ) - a ^ (3 ^ j : ℕ)| < 1)
    (hp : ∀ᶠ j : ℕ in atTop, Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊) :
    ∀ᶠ j : ℕ in atTop, ⌊a ^ (3 ^ j : ℕ)⌋₊ % 9 = 1 ∨ ⌊a ^ (3 ^ j : ℕ)⌋₊ % 9 = 8 := by
  have ha₀ : 0 < a := by linarith
  obtain ⟨J,hJ⟩ := hl.repeatable
  filter_upwards [eventually_ge_atTop J, floor_large ha 3, hs, hp] with j hj hbig hsj hpj
  by_contra h
  obtain ⟨B,hB⟩ := eventually_atTop.1
    ((floor_large ha ⌊a ^ (3 ^ j : ℕ)⌋₊).and (hs.and hp))
  obtain ⟨k,hk,h₂,hq⟩ := hJ j hj _ hpj hbig h B
  obtain ⟨hlt,hsk,hpk⟩ := hB k hk
  exact no_prime_return hpj hpk (by omega) hlt
    (trace_floor (by positivity) hsj) (trace_floor (by positivity) hsk)
    (by split <;> simp) (by split <;> simp) h₂ hq

theorem composite_of_signs {a : ℝ} (ha : 1 < a) {t : ℕ → ℤ} (hl : TraceLaws t)
    (hs : ∀ᶠ j in atTop, |(t j:ℝ) - a ^ (3 ^ j : ℕ)| < 1)
    (hpos : ∀ N, ∃ j ≥ N, a ^ (3 ^ j : ℕ) < (t j:ℝ))
    (hneg : ∀ N, ∃ j ≥ N, (t j:ℝ) < a ^ (3 ^ j : ℕ)) :
    {j : ℕ | 1 ≤ j ∧ 1 < ⌊a ^ (3 ^ j : ℕ)⌋₊ ∧ ¬ Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊}.Infinite := by
  intro hfin
  obtain ⟨B,hB⟩ := hfin.bddAbove
  have ha₀ : 0 < a := by linarith
  have hp : ∀ᶠ j : ℕ in atTop, Nat.Prime ⌊a ^ (3 ^ j : ℕ)⌋₊ := by
    filter_upwards [eventually_gt_atTop B, floor_large ha 1] with j hj hlarge
    exact of_not_not fun h => hj.not_ge (hB (show j ∈ _ from ⟨by omega,hlarge,h⟩))
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_ge_atTop 1).and (hs.and (prime_residues ha hl hs hp)))
  obtain ⟨j,hj,hpj⟩ := hpos N
  obtain ⟨k,hk,hnk⟩ := hneg N
  obtain ⟨hj',hsj,hrj⟩ := hN j hj
  obtain ⟨hk',hsk,hrk⟩ := hN k hk
  have ej := trace_floor (by positivity) hsj
  have ek := trace_floor (by positivity) hsk
  rw [ite_eq_left hpj] at ej
  rw [ite_eq_right hnk.not_gt] at ek
  have mj := hl.stable j hj'
  have mk := hl.stable k hk'
  omega

end PisotFloors
