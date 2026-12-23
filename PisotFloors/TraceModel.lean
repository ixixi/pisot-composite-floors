module

public import PisotFloors.Orbit
public import PisotFloors.PadicTrace

open Polynomial NumberField
@[expose] public section
noncomputable section
namespace PisotFloors

def definingPoly (a : ℝ) := minpoly ℤ (a:ℂ)

def modThree (P : ℤ[X]) := P.map (Int.castRingHom (ZMod 3))

def tau (a : ℝ) := traceLimit (traceAt a)

variable {a : ℝ}

theorem Pisot.monic (ha : Pisot a) : (definingPoly a).Monic :=
  minpoly.monic (show IsIntegral ℤ (a:ℂ) from ha.integral.algebraMap)

theorem Pisot.mapped (ha : Pisot a) :
    (definingPoly a).map (algebraMap ℤ ℂ) = (minpoly ℚ (a:ℂ)).map (algebraMap ℚ ℂ) := by
  have hi : IsIntegral ℤ (a:ℂ) := ha.integral.algebraMap
  rw [definingPoly, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp _ ) (algebraMap ℤ ℂ)]

theorem Pisot.root_list (ha : Pisot a) :
    (conjugates a).val = ((definingPoly a).map (algebraMap ℤ ℂ)).roots := by
  classical
  have hi : IsIntegral ℤ (a:ℂ) := ha.integral.algebraMap
  have hi' : IsIntegral ℚ (a:ℂ) := hi.tower_top
  have e : conjugates a = ((minpoly ℚ (a:ℂ)).aroots ℂ).toFinset := by
    ext
    rw [conjugates, Set.Finite.mem_toFinset, rootSet_def]
    rfl
  rw [e, Multiset.toFinset_val, ha.mapped]
  exact Multiset.dedup_eq_self.mpr (nodup_roots (minpoly.irreducible hi').separable.map)

theorem Pisot.factor (ha : Pisot a) :
    (definingPoly a).map (algebraMap ℤ ℂ) = ∏ x ∈ conjugates a, (X-C x) := by
  change _ = rootProduct (conjugates a).val
  rw [ha.root_list]
  exact (IsAlgClosed.splits _).eq_prod_roots_of_monic (ha.monic.map _)

/-- Lift the entire root multiset, even if the chosen monic polynomial has repeated roots. -/
theorem powerTrace_of_roots (P : ℤ[X]) (hp : P.Monic) (t : ℕ → ℤ)
    (ht : ∀ j : ℕ, (t j:ℂ) =
      (((P.map (algebraMap ℤ ℂ)).roots).map (· ^ (3^j : ℕ))).sum) : PowerTrace P t := by
  let r := (P.map (algebraMap ℤ ℂ)).roots
  have hi (x : ℂ) (hx : x ∈ r) : IsIntegral ℤ x := by
    refine ⟨P,hp,?_⟩
    rw [← eval_map]
    exact (mem_roots (hp.map _).ne_zero).mp hx
  let lift : {x // x ∈ r} → 𝓞 ℂ := fun x => ⟨x.val,hi _ x.property⟩
  let s := r.attach.map lift
  let f := algebraMap (𝓞 ℂ) ℂ
  have sm : s.map f = r := by
    unfold s
    rw [Multiset.map_map]
    exact r.attach_map_val
  refine ⟨s,?_,fun j => ?_⟩
  · apply Polynomial.map_injective f RingOfIntegers.coe_injective
    rw [rootProduct, Polynomial.map_multiset_prod, Multiset.map_map,
      Polynomial.map_map, RingHom.ext_int (f.comp _) (algebraMap ℤ ℂ)]
    have hh : P.map (algebraMap ℤ ℂ) = rootProduct r :=
      (IsAlgClosed.splits _).eq_prod_roots_of_monic (hp.map _)
    rw [hh, ← sm, rootProduct, Multiset.map_map]
    simp only [s, Multiset.map_map, Function.comp_def, Polynomial.map_sub, map_X, map_C]
  · apply RingOfIntegers.coe_injective
    change f _ = f _
    rw [map_intCast, map_multiset_sum, Multiset.map_map, ht]
    change (r.map (· ^ (3^j : ℕ))).sum = _
    rw [← sm, Multiset.map_map]
    simp only [Function.comp_def, _root_.map_pow]

theorem Pisot.powerTrace (ha : Pisot a) : PowerTrace (definingPoly a) (traceAt a) := by
  apply powerTrace_of_roots _ ha.monic
  intro j
  rw [← ha.root_list]
  exact ha.orbit_data.exact_sum j

theorem Pisot.limit_congr {b : ℝ} (ha : Pisot a) (hb : Pisot b)
    (he : modThree (definingPoly a) = modThree (definingPoly b)) : tau a = tau b :=
  ha.powerTrace.limit_eq hb.powerTrace ha.monic hb.monic he

end PisotFloors
