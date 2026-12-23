module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Cubing roots raises the precision of a polynomial congruence

For a primitive cube root w, the product P(X)P(wX)P(w²X) is the polynomial
of the cubed roots evaluated at X³. Its three linear variations agree at
every degree divisible by three. This works with multiplicities.
-/

noncomputable section
open Polynomial
namespace PisotFloors

variable {R : Type*} [CommRing R]

private def rot (w : R) := compRingHom (C w * X)

private theorem twice (w : R) (P : R[X]) : rot w (rot w P) = rot (w^2) P := by
  change (P.comp _).comp _ = P.comp _
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, ← sq]

private theorem thrice {w : R} (h : w^3 = 1) (P : R[X]) : rot w (rot (w^2) P) = P := by
  change (P.comp _).comp _ = P
  rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← map_mul, ← pow_succ, h,
    map_one, one_mul, comp_X]

private theorem invariant_coeff {w : R} (h : w^3 = 1) (P : R[X]) (i : ℕ) :
    (rot w P).coeff (3*i) = P.coeff (3*i) := by
  change (P.comp _).coeff _ = _
  rw [comp_C_mul_X_coeff, pow_mul, h, one_pow, mul_one]

private def orbitProduct (w : R) (P : R[X]) := P * rot w P * rot (w^2) P

private theorem gain {w : R} (hw : w^3 = 1) (P Q : R[X]) (m : ℕ)
    (e : (3:R[X])^(m+1) ∣ P - Q) (i : ℕ) :
    (3:R)^(m+2) ∣ (orbitProduct w P - orbitProduct w Q).coeff (3*i) := by
  obtain ⟨H,h⟩ := e
  let U := H * rot w Q * rot (w^2) Q
  let V := H * rot w H * rot (w^2) Q + H * rot w Q * rot (w^2) H +
    Q * rot w H * rot (w^2) H + 3^(m+1) * orbitProduct w H
  have eq : orbitProduct w P - orbitProduct w Q =
      C ((3:R)^(m+1)) * (U + rot w U + rot w (rot w U)) + C ((3:R)^(m+2)) * (3^m * V) := by
    rw [sub_eq_iff_eq_add.mp h]
    simp only [U, V, orbitProduct, map_mul, map_add, map_pow, map_ofNat, twice, thrice hw]
    ring
  rw [eq, coeff_add, coeff_C_mul, coeff_C_mul, coeff_add, coeff_add,
    invariant_coeff hw, invariant_coeff hw, invariant_coeff hw]
  exact ⟨U.coeff (3*i) + (3^m * V).coeff (3*i), by ring⟩

/-- The monic polynomial with the specified multiset of roots. -/
@[expose] public def rootProduct (s : Multiset R) : R[X] := (s.map fun x => X - C x).prod

private theorem orbit_cube {w : R} (hw : w^3 = 1) (hs : w^2+w+1 = 0) (s : Multiset R) :
    orbitProduct w (rootProduct s) = expand R 3 (rootProduct (s.map (· ^ 3))) := by
  induction s using Multiset.induction_on with
  | empty => simp [orbitProduct, rootProduct]
  | @cons x s ih =>
    have h : orbitProduct w (X - C x) = X^3 - C (x^3) := by
      have e : (C w : R[X])^2 + C w + 1 = 0 := by simpa using congrArg C hs
      have f : (C w : R[X])^3 = 1 := by simpa using congrArg C hw
      have r (a : R) : rot a (X-C x) = C a * X - C x := by
        change (X - C x).comp _ = _
        rw [sub_comp, X_comp, C_comp]
      rw [orbitProduct, r, r, map_pow, map_pow]
      linear_combination X^3 * f - X^2 * C x * (f + e) + X * C x ^ 2 * e
    have eq (x : R) (t : Multiset R) : rootProduct (x ::ₘ t) = (X-C x) * rootProduct t := by
      simp [rootProduct]
    rw [eq, Multiset.map_cons, eq, map_mul, map_sub, expand_X, expand_C, ← ih, ← h]
    simp only [orbitProduct, map_mul]
    ring

/-- One step of the coefficient congruence, over a ring containing a cube root. -/
public theorem cube_step {w : R} (hw : w^3 = 1) (hs : w^2+w+1 = 0)
    (s t : Multiset R) (m : ℕ) (h : (3:R[X])^(m+1) ∣ rootProduct s - rootProduct t) :
    (3:R[X])^(m+2) ∣ rootProduct (s.map (· ^ 3)) - rootProduct (t.map (· ^ 3)) := by
  rw [← map_ofNat C 3, ← map_pow, C_dvd_iff_dvd_coeff]
  intro i
  have e := gain hw _ _ m h i
  rw [orbit_cube hw hs, orbit_cube hw hs, ← map_sub, coeff_expand_mul' (by decide : 0 < 3)] at e
  exact e

private theorem root_cube_mod (s : Multiset R) :
    (3:R[X]) ∣ expand R 3 (rootProduct (s.map (· ^ 3))) - rootProduct s ^ 3 := by
  induction s using Multiset.induction_on with
  | empty => simp [rootProduct]
  | @cons x s ih =>
    have eq (x : R) (t : Multiset R) : rootProduct (x ::ₘ t) = (X-C x) * rootProduct t := by
      simp [rootProduct]
    obtain ⟨u,hu⟩ := ih
    rw [eq, Multiset.map_cons, eq, map_mul, map_sub, expand_X, expand_C,
      sub_eq_iff_eq_add.mp hu, map_pow]
    refine ⟨(X^3 - C x ^ 3) * u + X * C x * (X - C x) * rootProduct s ^ 3, ?_⟩
    ring

public theorem map_mod_three (P Q : ℤ[X]) (h : P.map (Int.castRingHom (ZMod 3)) =
    Q.map (Int.castRingHom (ZMod 3))) :
    (3:R[X]) ∣ P.map (Int.castRingHom R) - Q.map (Int.castRingHom R) := by
  rw [← Polynomial.map_sub, ← map_ofNat C 3, C_dvd_iff_dvd_coeff]
  intro i
  have hz := congrArg (fun p : (ZMod 3)[X] => p.coeff i) (sub_eq_zero.mpr h)
  rw [← Polynomial.map_sub] at hz
  simp only [coeff_map, Int.coe_castRingHom, coeff_zero] at hz
  have h3 : (3:ℤ) ∣ (P-Q).coeff i := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  rw [coeff_map, Int.coe_castRingHom]
  simpa using (map_dvd (Int.castRingHom R) h3)

public theorem cube_base (s : Multiset R) (P : ℤ[X])
    (hp : rootProduct s = P.map (Int.castRingHom R)) :
    (3:R[X]) ∣ rootProduct (s.map (· ^ 3)) - rootProduct s := by
  have h : (P^3).map (Int.castRingHom (ZMod 3)) =
      (expand ℤ 3 P).map (Int.castRingHom (ZMod 3)) := by
    rw [Polynomial.map_pow, map_expand, ← map_frobenius_expand 3]
    ext i
    rw [coeff_map, frobenius_def, ZMod.pow_card]
  have hd := map_mod_three (R := R) _ _ h
  rw [Polynomial.map_pow, map_expand, ← hp] at hd
  have he := dvd_add (root_cube_mod s) hd
  rw [sub_add_sub_cancel, ← map_sub, ← map_ofNat C 3, C_dvd_iff_dvd_coeff] at he
  rw [← map_ofNat C 3, C_dvd_iff_dvd_coeff]
  intro i
  simpa only [coeff_expand_mul' (by decide : 0 < 3)] using he (3*i)

end PisotFloors
