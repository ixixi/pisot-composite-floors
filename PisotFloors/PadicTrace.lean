module

public import PisotFloors.CubeLift
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly

open Polynomial NumberField Filter Topology
noncomputable section
@[expose] public section
namespace PisotFloors

/-- A factorization with multiplicities, including the integer power sums at 3^j. -/
def PowerTrace (P : ℤ[X]) (t : ℕ → ℤ) : Prop :=
  ∃ s : Multiset (𝓞 ℂ), rootProduct s = P.map (Int.castRingHom (𝓞 ℂ)) ∧
    ∀ j : ℕ, (t j : 𝓞 ℂ) = (s.map (· ^ (3 ^ j : ℕ))).sum

private theorem descend {n : ℤ} {j : ℕ} (h : (3:𝓞 ℂ)^j ∣ (n:𝓞 ℂ)) :
    (3:ℤ)^j ∣ n := by
  obtain ⟨x,hx⟩ := h
  have e : (n:ℂ) = 3^j * (x:ℂ) := by simpa only [map_intCast, map_mul, map_pow, map_ofNat, RingOfIntegers.coe_eq_algebraMap] using congrArg (algebraMap (𝓞 ℂ) ℂ) hx
  have he : algebraMap ℚ ℂ ((n:ℚ) / 3^j) = (x:ℂ) := by
    rw [map_div₀, map_intCast, map_pow, map_ofNat]
    rw [div_eq_iff (pow_ne_zero _ (by norm_num : (3:ℂ) ≠ 0)), e, mul_comm]
  have hi : IsIntegral ℤ ((n:ℚ)/3^j) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [he]
    exact x.2
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [eq_div_iff (by positivity), mul_comm, eq_intCast] at hy
  exact ⟨y, by exact_mod_cast hy.symm⟩

private theorem third_root : ∃ w : 𝓞 ℂ, w ^ 3 = 1 ∧ w ^ 2 + w + 1 = 0 := by
  have h := Complex.isPrimitiveRoot_exp 3 (by decide)
  let w : 𝓞 ℂ := ⟨_, h.isIntegral (by decide)⟩
  have e : w ^ 3 = 1 := RingOfIntegers.ext (by
    rw [RingOfIntegers.coe_eq_algebraMap, map_pow, RingOfIntegers.coe_eq_algebraMap, map_one]
    exact h.pow_eq_one)
  have hn : w ≠ 1 := fun he => h.ne_one (by decide) (by
    change (w:ℂ) = 1
    rw [he, RingOfIntegers.coe_eq_algebraMap, map_one])
  refine ⟨w,e, (mul_eq_zero.mp (show (w-1)*(w^2+w+1) = 0 by
    linear_combination e)).resolve_left (sub_ne_zero.mpr hn)⟩

private theorem contract (s u : Multiset (𝓞 ℂ)) (hc : s.card = u.card)
    (h : (3:(𝓞 ℂ)[X]) ∣ rootProduct s - rootProduct u) (j : ℕ) :
    (3:𝓞 ℂ)^(j+1) ∣ (s.map (· ^ (3^j : ℕ))).sum - (u.map (· ^ (3^j : ℕ))).sum := by
  obtain ⟨w, hw, he⟩ := third_root
  have d : (3:(𝓞 ℂ)[X])^(j+1) ∣ rootProduct (s.map (· ^ (3^j : ℕ))) -
      rootProduct (u.map (· ^ (3^j : ℕ))) := by
    induction j with
    | zero => simpa using h
    | succ j ih =>
      simpa only [Multiset.map_map, Function.comp_def, pow_succ (3:ℕ) j, pow_mul] using
        cube_step hw he _ _ j ih
  by_cases hz : s.card = 0
  · simp [Multiset.card_eq_zero.mp hz, Multiset.card_eq_zero.mp (hc.symm.trans hz)]
  rw [← map_ofNat C 3, ← map_pow, C_dvd_iff_dvd_coeff] at d
  have aux (t : Multiset (𝓞 ℂ)) (ht : t.card = s.card) :
      (rootProduct t).coeff (s.card - 1) = -t.sum := by
    rw [← ht]
    exact multiset_prod_X_sub_C_coeff_card_pred t (by omega)
  have a := d (s.card-1)
  rw [coeff_sub, aux _ (Multiset.card_map ..), aux _ ((Multiset.card_map ..).trans hc.symm),
    ← neg_sub'] at a
  exact dvd_neg.mp a

variable {P Q : ℤ[X]} {t u : ℕ → ℤ}

/-- Consecutive traces agree modulo 3^(j+1). -/
theorem PowerTrace.step (ht : PowerTrace P t) (j : ℕ) :
    (3:ℤ)^(j+1) ∣ t (j+1) - t j := by
  obtain ⟨s,hp,hs⟩ := ht
  apply descend
  rw [Int.cast_sub, hs, hs]
  simpa only [Multiset.map_map, Function.comp_def, pow_succ' (3:ℕ) j, pow_mul] using
    contract _ _ (Multiset.card_map ..) (cube_base s P hp) j

theorem PowerTrace.congr (ht : PowerTrace P t) (hu : PowerTrace Q u)
    (hP : P.Monic) (hQ : Q.Monic)
    (e : P.map (Int.castRingHom (ZMod 3)) = Q.map (Int.castRingHom (ZMod 3))) (j : ℕ) :
    (3:ℤ)^(j+1) ∣ t j - u j := by
  obtain ⟨s,hp,hs⟩ := ht
  obtain ⟨v,hq,hv⟩ := hu
  have deg (x : Multiset (𝓞 ℂ)) : (rootProduct x).natDegree = x.card := by
    exact natDegree_multiset_prod_X_sub_C_eq_card x
  have hc : s.card = v.card := by
    rw [← deg, ← deg, hp, hq, hP.natDegree_map, hQ.natDegree_map,
      ← hP.natDegree_map (Int.castRingHom (ZMod 3)), e, hQ.natDegree_map]
  apply descend
  rw [Int.cast_sub, hs, hv]
  exact contract s v hc (by rw [hp,hq]; exact map_mod_three P Q e) j

/-- The 3-adic trace limit. -/
def traceLimit (t : ℕ → ℤ) : ℤ_[3] := limUnder atTop (fun j => (t j : ℤ_[3]))

theorem PowerTrace.limit (ht : PowerTrace P t) :
    Tendsto (fun j => (t j : ℤ_[3])) atTop (𝓝 (traceLimit t)) ∧
    ∀ j, PadicInt.toZModPow (j+1) (traceLimit t) = (t j : ZMod (3^(j+1))) := by
  have h (j : ℕ) : ((3:ℕ):ℤ)^j ∣ t (j+1) - t j :=
    (pow_dvd_pow _ (Nat.le_succ j)).trans (ht.step j)
  let a : ℤ_[3] := PadicInt.ofIntSeq t (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub t 3 h)
  have res (j : ℕ) : PadicInt.toZModPow j a = (t j : ZMod (3^j)) :=
    PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub t 3 h j
  have conv : Tendsto (fun j => (t j : ℤ_[3])) atTop (𝓝 a) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt 3 hε
    filter_upwards [eventually_ge_atTop k] with j hj
    rw [dist_eq_norm]
    apply lt_of_le_of_lt _ hk
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton]
    apply (pow_dvd_pow _ hj).trans
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
      map_sub, map_intCast, res, sub_self]
  unfold traceLimit
  rw [conv.limUnder_eq]
  refine ⟨conv,fun j => (res _).trans ?_⟩
  symm
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]
  exact ht.step j

theorem PowerTrace.limit_eq (ht : PowerTrace P t) (hu : PowerTrace Q u)
    (hP : P.Monic) (hQ : Q.Monic)
    (e : P.map (Int.castRingHom (ZMod 3)) = Q.map (Int.castRingHom (ZMod 3))) :
    traceLimit t = traceLimit u := by
  apply PadicInt.ext_of_toZModPow.mp
  rintro (_|j)
  · have : Subsingleton (ZMod (3^0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  rw [ht.limit.2, hu.limit.2, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]
  exact ht.congr hu hP hQ e j

end PisotFloors
