module

public import PisotFloors.Progressions
public import PisotFloors.TraceModel

open Filter Topology Polynomial

@[expose] public section
namespace PisotFloors

variable {a : ℝ}

private theorem tendsto_integer {t : ℕ → ℤ} {b : ℤ}
    (h : ∀ m : ℕ, ∀ᶠ j in atTop, (3:ℤ)^m ∣ t j - b) :
    Tendsto (fun j => (t j:ℤ_[3])) atTop (𝓝 (b:ℤ_[3])) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨k,hk⟩ := PadicInt.exists_pow_neg_lt 3 hε
  filter_upwards [h k] with j hj
  rw [dist_eq_norm, ← Int.cast_sub]
  apply lt_of_le_of_lt _ hk
  rw [PadicInt.norm_int_le_pow_iff_dvd]
  exact hj

/-- A single sign and a single parity choice work at every precision. -/
theorem Pisot.restriction (ha : Pisot a) (hn : ¬ CompositeProgression a) :
    ∃ h e : ℤ, (h = 0 ∨ h = 1) ∧ (e = -1 ∨ e = 1) ∧
      9 ∣ traceAt a 1 - (h+e) ∧ (∀ᶠ j in atTop, parityChoice (traceAt a j) = h) ∧
      tau a = (↑(h+e) : ℤ_[3]) ∧
      ((∀ᶠ j in atTop, (floorAt a j).Prime) → ∀ᶠ j in atTop, correction a j = h) := by
  have stable := ha.orbit_data.laws.stable
  obtain ⟨i,hi,e,he,hei⟩ := ((eventually_ge_atTop 1).and (ha.no_progression_mod hn 2)).exists
  let h := parityChoice (traceAt a i)
  have hh := parityChoice_cases (traceAt a i)
  have r : 9 ∣ traceAt a 1 - (h+e) := by
    change 9 ∣ traceAt a i - (h+e) at hei
    have := stable i hi
    omega
  have fixed (m : ℕ) : ∀ᶠ j in atTop, parityChoice (traceAt a j) = h ∧
      (3:ℤ)^m ∣ traceAt a j - (h+e) := by
    filter_upwards [ha.no_progression_mod hn (m+2), eventually_ge_atTop 1] with j hj hj'
    obtain ⟨s,hs,hsj⟩ := hj
    have r' : 9 ∣ traceAt a j - (parityChoice (traceAt a j)+s) :=
      (pow_dvd_pow (3:ℤ) (show 2 ≤ m+2 by omega)).trans hsj
    have hc := parityChoice_cases (traceAt a j)
    have := stable j hj'
    change h = 0 ∨ h = 1 at hh
    have key : parityChoice (traceAt a j) = h ∧ s = e := by omega
    rw [key.1,key.2] at hsj
    exact ⟨key.1, (pow_dvd_pow _ (by omega : m ≤ m+2)).trans hsj⟩
  have hc := (fixed 0).mono (fun _ x => x.1)
  refine ⟨h,e,hh,he,r,hc,tendsto_nhds_unique ha.powerTrace.limit.1
    (tendsto_integer (fun m => (fixed m).mono (fun _ x => x.2))),?_⟩
  intro hp
  filter_upwards [hp, ha.odd_choice, hc] with j p ho heq
  exact (ho p).trans heq

/-- Theorem 4.1, with the reduction and the correction explicitly identified. -/
theorem pisot_progression_criterion (a : ℝ) (ha : Pisot a) :
    Tendsto (fun j => (traceAt a j : ℤ_[3])) atTop (𝓝 (tau a)) ∧
    (∀ b : ℝ, Pisot b → modThree (definingPoly a) = modThree (definingPoly b) →
      tau a = tau b) ∧
    (¬ CompositeProgression a → ∃ h e : ℤ, (h = 0 ∨ h = 1) ∧ (e = -1 ∨ e = 1) ∧
      (∀ᶠ j in atTop, parityChoice (traceAt a j) = h) ∧ tau a = (↑(h+e) : ℤ_[3]) ∧
      ((∀ᶠ j in atTop, (floorAt a j).Prime) → ∀ᶠ j in atTop, correction a j = h)) := by
  refine ⟨ha.powerTrace.limit.1, fun _ hb => ha.limit_congr hb, fun hn => ?_⟩
  obtain ⟨h,e,hh,he,_,hc,ht,hf⟩ := ha.restriction hn
  exact ⟨h,e,hh,he,hc,ht,hf⟩

/-- The stabilization assertion of Lemma 2.3. -/
theorem Pisot.eventual_correction (ha : Pisot a)
    (hp : ∀ᶠ j in atTop, (floorAt a j).Prime) :
    ∃ h : ℤ, (h = 0 ∨ h = 1) ∧ ∀ᶠ j in atTop, correction a j = h := by
  obtain ⟨h,_,hh,_,_,_,_,hc⟩ := ha.restriction (eventually_prime_no_progression hp)
  exact ⟨h,hh,hc hp⟩

/-- Corollary 4.2, first test. -/
theorem Pisot.progression_mod_nine (ha : Pisot a)
    (hr : 3 ≤ traceAt a 1 % 9 ∧ traceAt a 1 % 9 ≤ 7) : CompositeProgression a := by
  by_contra hn
  obtain ⟨h,e,hh,he,hr',_⟩ := ha.restriction hn
  omega

/-- The real proper conjugate is strictly larger in modulus than every other
proper conjugate. -/
def DominantReal (a b : ℝ) : Prop :=
  IsConjRoot ℚ (a:ℂ) (b:ℂ) ∧ b ≠ a ∧ ∀ z : ℂ, IsConjRoot ℚ (a:ℂ) z →
    z ≠ (a:ℂ) → z ≠ (b:ℂ) → ‖z‖ < ‖(b:ℂ)‖

noncomputable def realChoice (b : ℝ) : ℤ := if 0 < b then 1 else 0

theorem Pisot.real_correction (ha : Pisot a) {b : ℝ} (hb : DominantReal a b) :
    ∀ᶠ j in atTop, correction a j = realChoice b := by
  classical
  have hn : b ≠ 0 := by
    intro h
    have e := hb.1.symm
    rw [h,Complex.ofReal_zero] at e
    have he := e.eq_zero
    have : 0 < a := zero_lt_one.trans ha.one_lt
    exact (Complex.ofReal_ne_zero.mpr this.ne') he
  let T := ((conjugates a).erase (a:ℂ)).erase (b:ℂ)
  have hA : (a:ℂ) ∈ conjugates a := ha.mem_conjugates.mpr .refl
  have hB : (b:ℂ) ∈ (conjugates a).erase (a:ℂ) :=
    Finset.mem_erase.mpr ⟨Complex.ofReal_injective.ne hb.2.1,ha.mem_conjugates.mpr hb.1⟩
  have gap (z : ℂ) (hz : z ∈ T) : ‖z / (b:ℂ)‖ < 1 := by
    simp only [T,Finset.mem_erase] at hz
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hn))]
    exact hb.2.2 _ (ha.mem_conjugates.mp hz.2.2) hz.2.1 hz.1
  filter_upwards [small_sum T (fun z => z / (b:ℂ)) gap zero_lt_one] with j hj
  set n := (3^j : ℕ)
  have eq : ((traceAt a j:ℝ) - a^n) / b^n =
      1 + (∑ x ∈ T, (x / (b:ℂ)) ^ n).re := by
    have hs := ha.orbit_data.exact_sum j
    rw [← Finset.add_sum_erase _ _ hA, ← Finset.add_sum_erase _ _ hB] at hs
    change (traceAt a j:ℂ) = (a:ℂ)^n + ((b:ℂ)^n + ∑ x ∈ T, x^n) at hs
    have er := congrArg Complex.re hs
    rw [Complex.intCast_re, Complex.add_re, Complex.add_re, ← Complex.ofReal_pow,
      ← Complex.ofReal_pow, Complex.ofReal_re, Complex.ofReal_re] at er
    simp only [div_pow, ← Finset.sum_div, ← Complex.ofReal_pow, Complex.div_ofReal_re]
    rw [er, add_sub_cancel_left, add_div, div_self (pow_ne_zero _ hn)]
  have pos : 0 < ((traceAt a j:ℝ) - a^n) / b^n := by
    rw [eq]
    linarith [(abs_lt.mp hj).1]
  unfold correction realChoice
  have odd : Odd n := Odd.pow (by decide : Odd 3)
  rcases div_pos_iff.mp pos with h|h
  · rw [ite_eq_left (sub_pos.mp h.1), ite_eq_left (odd.pow_pos_iff.mp h.2)]
  rw [ite_eq_right (sub_neg.mp h.1).not_gt, ite_eq_right (odd.pow_neg_iff.mp h.2).not_gt]

/-- Corollary 4.2, second test. -/
theorem Pisot.progression_real (ha : Pisot a) {b : ℝ} (hb : DominantReal a b)
    (ht : tau a - (realChoice b:ℤ_[3]) ≠ -1 ∧ tau a - (realChoice b:ℤ_[3]) ≠ 1) :
    CompositeProgression a := by
  by_contra hn
  obtain ⟨h,e,_,he,_,hc,hl,_⟩ := ha.restriction hn
  by_cases hh : realChoice b = h
  · rw [hh,hl,Int.cast_add,add_sub_cancel_left] at ht
    rcases he with rfl|rfl <;> simp at ht
  apply hn
  refine ⟨1,1,by decide,by decide,?_⟩
  have tail := tail_progression 1 1 (by decide)
  filter_upwards [tail.eventually (floor_large ha.one_lt 1), tail.eventually ha.odd_choice,
    tail.eventually hc, tail.eventually (ha.real_correction hb)] with i hbig ho hp hr
  exact ⟨hbig, fun hprime => hh (hr.symm.trans ((ho hprime).trans hp))⟩

end PisotFloors
