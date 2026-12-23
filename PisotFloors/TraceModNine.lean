module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Ring

open NumberField

public section

namespace PisotFloors

/-- Two successive cubings, before specialization to conjugates. -/
theorem two_cubes {R ι : Type*} [CommRing R] (S : Finset ι) (x : ι → R) :
    ∃ a b : R, (∑ i ∈ S, x i ^ 3) = (∑ i ∈ S, x i) ^ 3 + 3*a ∧
      (∑ i ∈ S, x i ^ 9) = (∑ i ∈ S, x i ^ 3) ^ 3 + 3*a^3 + 9*b := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | @insert i S hi ih =>
    obtain ⟨a,b,h₁,h₂⟩ := ih
    let s := ∑ j ∈ S, x j
    let y := x i
    let c := s * y * (s + y)
    refine ⟨a-c, b + a^2*c - a*c^2 + s^3*y^3*c - a*y^3*(2*s^3 + 3*a + y^3), ?_, ?_⟩
    · simp only [Finset.sum_insert hi, h₁, c, s, y]
      ring
    · simp only [Finset.sum_insert hi, h₂, h₁, c, s, y]
      ring

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

theorem fixed_integer {y : K} (hi : IsIntegral ℤ y)
    (hf : ∀ σ : Gal(K/ℚ), σ y = y) : ∃ t : ℤ, (t : K) = y := by
  obtain ⟨r,rfl⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y).mpr hf
  have hr : IsIntegral ℤ r := isIntegral_algebraMap_iff.mp hi
  obtain ⟨t,rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hr
  exact ⟨t, by simp⟩

private theorem integer_factor {x : 𝓞 K} {d n : ℤ} (hd : d ≠ 0)
    (he : (d : 𝓞 K) * x = n) : ∃ t : ℤ, (t : 𝓞 K) = x := by
  let f := algebraMap (𝓞 K) K
  have h : (d : K) * f x = n := by simpa using congrArg f he
  have hi : IsIntegral ℤ (f x) := (RingOfIntegers.isIntegral x).algebraMap
  have hf (σ : Gal(K/ℚ)) : σ (f x) = f x := by
    apply mul_left_cancel₀ (show (d:K) ≠ 0 by exact_mod_cast hd)
    rw [h]
    simpa using congrArg σ h
  obtain ⟨t,ht⟩ := fixed_integer hi hf
  exact ⟨t, RingOfIntegers.ext (by simpa [RingOfIntegers.coe_eq_algebraMap] using ht)⟩

private theorem cube_dvd (n : ℤ) : 3 ∣ n ^ 3 - n := by
  have e := ZMod.pow_card (n : ZMod 3)
  change ((3:ℕ):ℤ) ∣ n ^ 3 - n
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  exact sub_eq_zero.mpr e

/-- Integral power sums of algebraic integers stabilize modulo 9
after the first cubing. -/
theorem trace_nine {ι : Type*} (S : Finset ι) (x : ι → 𝓞 K)
    {r s t : ℤ} (hr : (r : 𝓞 K) = ∑ i ∈ S, x i)
    (hs : (s : 𝓞 K) = ∑ i ∈ S, x i ^ 3)
    (ht : (t : 𝓞 K) = ∑ i ∈ S, x i ^ 9) : 9 ∣ t - s := by
  obtain ⟨a,b,h₁,h₂⟩ := two_cubes S x
  rw [← hr, ← hs] at h₁
  rw [← hs, ← ht] at h₂
  obtain ⟨u,hu⟩ := integer_factor (x := a) (n := s-r^3) (by decide : (3:ℤ) ≠ 0)
    (by push_cast; rw [h₁]; ring)
  rw [← hu] at h₁ h₂
  obtain ⟨v,hv⟩ := integer_factor (x := b) (n := t-s^3-3*u^3) (by decide : (9:ℤ) ≠ 0)
    (by push_cast; rw [h₂]; ring)
  rw [← hv] at h₂
  have e₁ : s = r^3 + 3*u := by exact_mod_cast h₁
  have e₂ : t = s^3 + 3*u^3 + 9*v := by exact_mod_cast h₂
  obtain ⟨w,hw⟩ := cube_dvd r
  obtain ⟨z,hz⟩ := cube_dvd u
  have e : s = r + 3*(w+u) := by omega
  refine ⟨r^2*(w+u) + 3*r*(w+u)^2 + 3*(w+u)^3 + z + v, ?_⟩
  rw [e₂, sub_eq_iff_eq_add.mp hz, e]
  linear_combination hw

end PisotFloors
