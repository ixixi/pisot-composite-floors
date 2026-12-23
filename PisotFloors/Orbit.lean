module

public import PisotFloors.CompositeOften
public import PisotFloors.Conjugates
public import PisotFloors.Dominance
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.FieldTheory.Minpoly.IsConjRoot
public import Mathlib.FieldTheory.SplittingField.Construction

open Filter Polynomial NumberField
open scoped ComplexConjugate

@[expose] public section
namespace PisotFloors

/-- The Pisot hypotheses, allowing degree one. -/
structure Pisot (a : ℝ) : Prop where
  one_lt : 1 < a
  integral : IsIntegral ℤ a
  small : ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ < 1

def DominantPair (a : ℝ) : Prop :=
  ∃ z : ℂ, IsConjRoot ℚ (a:ℂ) z ∧ z.im ≠ 0 ∧
    ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ ≤ ‖z‖

noncomputable def conjugates (a : ℝ) :=
  ((minpoly ℚ (a:ℂ)).rootSet_finite ℂ).toFinset

/-- The sum is an integer by orbit_data, so the floor here is exact. -/
noncomputable def traceAt (a : ℝ) (j : ℕ) :=
  ⌊(∑ x ∈ conjugates a, x ^ (3^j : ℕ)).re⌋

noncomputable def floorAt (a : ℝ) (j : ℕ) := ⌊a ^ (3^j : ℕ)⌋₊

def SignedVisits (a : ℝ) (t : ℕ → ℤ) : Prop :=
  ∀ N : ℕ, (∃ j ≥ N, a ^ (3^j : ℕ) < (t j:ℝ)) ∧
    ∃ j ≥ N, (t j:ℝ) < a ^ (3^j : ℕ)

def Returns (t : ℕ → ℤ) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ (q : ℕ), q.Prime → ∀ j k : ℕ,
    3^k ≡ 3^j [MOD q ^ (2*d) - 1] → (q:ℤ) ∣ t k - t j

structure OrbitData (a : ℝ) : Prop where
  exact_sum : ∀ j : ℕ, (traceAt a j:ℂ) = ∑ x ∈ conjugates a, x ^ (3^j : ℕ)
  laws : TraceLaws (traceAt a)
  returns : Returns (traceAt a)
  close : ∀ᶠ j : ℕ in atTop, |(traceAt a j:ℝ) - a ^ (3 ^ j : ℕ)| < 1
  separation : ∀ z : ℂ, IsConjRoot ℚ (a:ℂ) z → z.im ≠ 0 →
    (∀ n : ℕ, 0 < n → conj (z ^ n) ≠ z ^ n) ∧
    ∀ x : ℂ, IsConjRoot ℚ (a:ℂ) x → ‖x‖ = ‖z‖ → x = z ∨ x = conj z
  visits : DominantPair a → SignedVisits a (traceAt a)

theorem Pisot.mem_conjugates {a : ℝ} (ha : Pisot a) {z : ℂ} :
    z ∈ conjugates a ↔ IsConjRoot ℚ (a:ℂ) z := by
  have hi : IsIntegral ℤ (a:ℂ) := ha.integral.algebraMap
  rw [conjugates, Set.Finite.mem_toFinset, isConjRoot_iff_mem_minpoly_rootSet hi.tower_top]

private theorem in_field {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    (f : K →ₐ[ℚ] ℂ) (a : ℝ) (ha : 1 < a) (hi : IsIntegral ℤ (a:ℂ))
    (hsplit : ((minpoly ℚ (a:ℂ)).map (algebraMap ℚ K)).Splits)
    (hpisot : ∀ y : ℂ, IsConjRoot ℚ (a:ℂ) y → y ≠ ↑a → ‖y‖ < 1) : OrbitData a := by
  classical
  let p := minpoly ℚ (a:ℂ)
  let S := (p.rootSet_finite K).toFinset
  have hi' : IsIntegral ℚ (a:ℂ) := hi.tower_top
  have lift (u : ℂ) (hu : IsConjRoot ℚ (a:ℂ) u) : ∃ x ∈ S, f x = u := by
    have h := (isConjRoot_iff_mem_minpoly_rootSet hi').mp hu
    rw [← hsplit.image_rootSet f] at h
    obtain ⟨x,hx,he⟩ := h
    exact ⟨x,Set.Finite.mem_toFinset _ |>.mpr hx,he⟩
  obtain ⟨A,hA,ef⟩ := lift _ .refl
  have hc (x : K) : x ∈ S ↔ IsConjRoot ℚ A x := by
    rw [← isConjRoot_algHom_iff f, ef, isConjRoot_iff_mem_minpoly_rootSet hi',
      ← hsplit.image_rootSet f]
    change x ∈ (p.rootSet_finite K).toFinset ↔ f x ∈ f '' p.rootSet K
    rw [Set.Finite.mem_toFinset]
    constructor
    · exact fun h => ⟨x,h,rfl⟩
    · rintro ⟨y,hy,e⟩
      exact f.injective e ▸ hy
  have hf (x : K) (hx : x ∈ S) : IsConjRoot ℚ (a:ℂ) (f x) :=
    ef ▸ (isConjRoot_algHom_iff f).mpr ((hc x).mp hx)
  have ne (x : K) (hx : x ≠ A) : f x ≠ ↑a := ef ▸ f.injective.ne hx
  have hsmall (x : K) (hx : x ∈ S) (hxA : x ≠ A) := hpisot _ (hf x hx) (ne x hxA)
  have hbig : 1 < ‖f A‖ := by
    rw [ef, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < a)]
    exact ha
  have hn (x : K) (hx : x ∈ S) : x ≠ 0 := by
    intro h
    have h0 := ((hc _).mp (h ▸ hx : (0:K) ∈ S)).symm.eq_zero
    norm_num [h0] at hbig
  have hconj (x : K) (hx : x ∈ S) : ∃ y ∈ S, f y = conj (f x) :=
    lift _ ((hf x hx).trans (isConjRoot_of_algEquiv _ (Complex.conjAe.restrictScalars ℚ)))
  have hmov (x : K) (hx : x ∈ S) := ((hc x).mp hx).exists_algEquiv
  have hiA : IsIntegral ℤ A :=
    (isIntegral_algHom_iff (f.restrictScalars ℤ) f.injective).mp (ef.symm ▸ hi)
  have hint (x : K) (hx : x ∈ S) : IsIntegral ℤ x := by
    obtain ⟨σ,hσ⟩ := hmov x hx
    exact (isIntegral_algHom_iff (σ.toAlgHom.restrictScalars ℤ) σ.injective).mp
      (show IsIntegral ℤ (σ x) from hσ.symm ▸ hiA)
  have perm (σ : Gal(K/ℚ)) (x : K) : x ∈ S ↔ σ x ∈ S := by
    rw [hc,hc]
    exact ⟨fun h => h.trans (isConjRoot_of_algEquiv x σ),
      fun h => h.trans (isConjRoot_of_algEquiv x σ).symm⟩
  obtain ⟨hp,t,ht,hl⟩ := orbit_trace S hint perm
  have sumC (j : ℕ) : (t j:ℂ) = ∑ x ∈ conjugates a, x ^ (3^j : ℕ) := by
    have et := congrArg f (ht j)
    simp only [map_intCast, map_sum, map_pow] at et
    rw [et]
    apply Finset.sum_bij (fun x _ => f x)
    · exact fun x hx => (Set.Finite.mem_toFinset _).mpr
        ((isConjRoot_iff_mem_minpoly_rootSet hi').mp (hf x hx))
    · exact fun _ _ _ _ h => f.injective h
    · intro y hy
      obtain ⟨x,hx,e⟩ := lift _ ((isConjRoot_iff_mem_minpoly_rootSet hi').mpr
        ((Set.Finite.mem_toFinset _).mp hy))
      exact ⟨x,hx,e⟩
    · intros; rfl
  have ht' : traceAt a = t := by
    funext j
    rw [traceAt, ← sumC, Complex.intCast_re, Int.floor_intCast]
  have ret : Returns t := by
    let X : K → 𝓞 K := fun x => if hx : x ∈ S then (⟨x,hint x hx⟩ : 𝓞 K) else 0
    have tr (j : ℕ) : (t j:𝓞 K) = ∑ i ∈ S, X i ^ (3^j : ℕ) := by
      apply NumberField.RingOfIntegers.ext
      change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
      rw [map_intCast, ht, _root_.map_sum]
      simp only [_root_.map_pow]
      exact Finset.sum_congr rfl fun i hi => by simp [X,hi]; rfl
    exact ⟨_, Nat.card_pos (α := Gal(K/ℚ)), fun _ hq j k e =>
      reduce_sum S X hq (by positivity) (by positivity) e (tr k) (tr j)⟩
  let s (j : ℕ) : ℝ := (t j:ℝ) - a ^ (3 ^ j : ℕ)
  have eq (j) : s j = (∑ x ∈ S.erase A, f x ^ (3 ^ j : ℕ)).re := by
    have et := congrArg f (ht j)
    simp only [map_intCast, map_sum, map_pow] at et
    rw [← Finset.add_sum_erase _ _ hA, ef, ← Complex.ofReal_pow] at et
    have er := congrArg Complex.re et
    rw [Complex.intCast_re, Complex.add_re, Complex.ofReal_re] at er
    unfold s
    linarith
  have small : ∀ᶠ j in atTop, |s j| < 1 := by
    simp_rw [eq]
    exact small_sum _ f (fun x hx =>
      hsmall x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1) zero_lt_one
  have sep (u : ℂ) (hu : IsConjRoot ℚ (a:ℂ) u) (hnu : u.im ≠ 0) :
      (∀ n : ℕ, 0 < n → conj (u ^ n) ≠ u ^ n) ∧
      ∀ x : ℂ, IsConjRoot ℚ (a:ℂ) x → ‖x‖ = ‖u‖ → x = u ∨ x = conj u := by
    obtain ⟨z,hz,rfl⟩ := lift _ hu
    obtain ⟨w,hw,hwz⟩ := hconj z hz
    have hwne : w ≠ z := fun h =>
      hnu (Complex.conj_eq_iff_im.mp (hwz.symm.trans (congrArg f h)))
    obtain ⟨σ,hσ⟩ := hmov z hz
    obtain ⟨hnr,hgap⟩ := conjugate_gap f S hA hbig hsmall hp hn hconj hw hwz hwne
      σ hσ (fun x => (perm σ x).mp)
    refine ⟨hnr,fun x hx he => ?_⟩
    obtain ⟨y,hy,rfl⟩ := lift _ hx
    by_cases h : y = z
    · exact Or.inl (congrArg f h)
    have hyw : y = w := of_not_not fun h' => hgap y hy h h' he
    exact Or.inr ((congrArg f hyw).trans hwz)
  constructor
  · rw [ht']; exact sumC
  · rw [ht']; exact hl
  · rw [ht']; exact ret
  · rw [ht']; exact small
  · exact sep
  rw [ht']
  intro hdom
  obtain ⟨u,hu,hnu,hm⟩ := hdom
  obtain ⟨z,hz,rfl⟩ := lift _ hu
  obtain ⟨w,hw,hwz⟩ := hconj z hz
  have hwne : w ≠ z := fun h => hnu (Complex.conj_eq_iff_im.mp (hwz.symm.trans (congrArg f h)))
  have hzA : z ≠ A := fun h => hnu (by rw [h,ef,Complex.ofReal_im])
  have hwA : w ≠ A := fun h => by
    have he : f z = (a:ℂ) := by
      rw [← starRingEnd_self_apply (f z), ← hwz,h,ef,Complex.conj_ofReal]
    exact ne _ hzA he
  obtain ⟨hnr,hgap⟩ := sep _ hu hnu
  let T := ((S.erase A).erase z).erase w
  have gap (x) (hx : x ∈ T) : ‖f x‖ < ‖f z‖ := by
    simp only [T,Finset.mem_erase] at hx
    have hx' := hf x hx.2.2.2
    refine (hm _ hx' (ne _ hx.2.2.1)).lt_of_ne fun h => ?_
    rcases hgap _ hx' h with h'|h'
    · exact hx.2.1 (f.injective h')
    exact hx.1 (f.injective (h'.trans hwz.symm))
  have pair (j) : s j = (f z ^ (3 ^ j : ℕ) + conj (f z) ^ (3 ^ j : ℕ) +
      ∑ i ∈ T, f i ^ (3 ^ j : ℕ)).re := by
    have hz' : z ∈ S.erase A := Finset.mem_erase.mpr ⟨hzA,hz⟩
    have hw' : w ∈ (S.erase A).erase z := Finset.mem_erase.mpr
      ⟨hwne,Finset.mem_erase.mpr ⟨hwA,hw⟩⟩
    rw [eq, ← Finset.add_sum_erase _ _ hz', ← Finset.add_sum_erase _ _ hw', hwz, add_assoc]
  have hzpos : 0 < ‖f z‖ := norm_pos_iff.mpr ((_root_.map_ne_zero f).mpr (hn z hz))
  have signs := pair_signs T f hzpos hnr gap s pair
  intro N
  obtain ⟨⟨j,hj,hj'⟩,⟨k,hk,hk'⟩⟩ := signs N
  exact ⟨⟨j,hj,sub_pos.mp hj'⟩,⟨k,hk,sub_neg.mp hk'⟩⟩

theorem Pisot.orbit_data {a : ℝ} (ha : Pisot a) : OrbitData a := by
  let p := minpoly ℚ (a:ℂ)
  let K := p.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  have : IsGalois ℚ K := IsGalois.mk
  exact in_field (K := K) IsAlgClosed.lift a ha.one_lt ha.integral.algebraMap
    (SplittingField.splits p) ha.small

/-- Lemma 3.1 for any nonreal conjugate, without a dominance assumption. -/
theorem Pisot.separation {a : ℝ} (ha : Pisot a) (z : ℂ)
    (hz : IsConjRoot ℚ (a:ℂ) z) (hn : z.im ≠ 0) :
    (∀ n : ℕ, 0 < n → conj (z ^ n) ≠ z ^ n) ∧
    ∀ x : ℂ, IsConjRoot ℚ (a:ℂ) x → ‖x‖ = ‖z‖ → x = z ∨ x = conj z :=
  ha.orbit_data.separation z hz hn

end PisotFloors
