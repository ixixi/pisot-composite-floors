module

public import PisotFloors.Newton

open Polynomial Filter NumberField
@[expose] public section
noncomputable section
namespace PisotFloors

def cubicPoly (B D : ℕ) : ℤ[X] := X^3 - C (B:ℤ)*X^2 + C (D:ℤ)

private theorem cubic_data (B D : ℕ)
    (hb : (B = 3 ∧ D = 1) ∨ (8 ≤ B ∧ D = 2)) :
    ∃ a : ℝ, (B:ℝ)-1 < a ∧ a < B ∧ a^3 - B*a^2 + D = 0 ∧
      Pisot a ∧ definingPoly a = cubicPoly B D ∧ traceAt a 1 = (B:ℤ)^3 - 3*D ∧
      traceAt a 2 = (B:ℤ)^9 - 9*D*(B:ℤ)^6 + 18*(D:ℤ)^2*(B:ℤ)^3 - 3*(D:ℤ)^3 := by
  have hB : (3:ℝ) ≤ B := by exact_mod_cast (by omega : 3 ≤ B)
  have hD : (0:ℝ) < D := by exact_mod_cast (by omega : 0 < D)
  have hle : (D:ℝ) ≤ 2 := by exact_mod_cast (by omega : D ≤ 2)
  let f (x : ℝ) := x^3-B*x^2+D
  have hi : (0:ℝ) ∈ Set.Ioo (f (B-1)) (f B) := by
    unfold f
    constructor <;> nlinarith
  obtain ⟨a,⟨lo,up⟩,hr⟩ := intermediate_value_Ioo (by linarith : (B:ℝ)-1 ≤ B)
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn) hi
  unfold f at hr
  have ha : 2 < a := by linarith
  have hpos : 0 < a := by linarith
  have hsmall : ((B:ℝ)-a)*(1+a) < 1 := by
    have hs : (D:ℝ)*(1+a) < a^2 := by
      rcases hb with h|h
      · rw [h.2]; norm_num; nlinarith
      have : (8:ℝ) ≤ B := by exact_mod_cast h.1
      nlinarith [mul_le_mul_of_nonneg_right hle (show 0 ≤ 1+a by linarith)]
    apply lt_of_mul_lt_mul_left _ (sq_nonneg a)
    rw [← mul_assoc,show a^2*((B:ℝ)-a) = D by linarith,mul_one]
    exact hs
  have deg : (cubicPoly B D).natDegree = 3 := by
    unfold cubicPoly
    rw [natDegree_add_C,natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have hm : (cubicPoly B D).Monic := by
    rw [Monic,leadingCoeff,deg]
    norm_num [cubicPoly,coeff_C_mul_X_pow,coeff_C]
  have test : Pisot a ∧ definingPoly a = cubicPoly B D := by
    apply pisot_of_root_test (by linarith) _ hm
    · simp [cubicPoly,show D ≠ 0 by omega]
    · simpa [cubicPoly] using congrArg Complex.ofReal hr
    · have pos : 0 < 3*a^2-B*(2*a) := by nlinarith
      simpa [cubicPoly, derivative_mul,derivative_X_pow,map_ofNat] using
        Complex.ofReal_ne_zero.mpr pos.ne'
    intro z hz hn
    simp [cubicPoly] at hz
    have he : (a:ℂ)^3-B*(a:ℂ)^2+D = 0 := by exact_mod_cast hr
    have eq : z^2 = ((B:ℂ)-a)*(z+a) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr hn)
      linear_combination hz - he
    have g := congrArg norm eq
    rw [norm_pow,norm_mul,← Complex.ofReal_natCast,← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr up)] at g
    have t := norm_add_le z (a:ℂ)
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos] at t
    by_contra! h
    have step : ‖z‖^2 ≤ ((B:ℝ)-a)*(1+a)*‖z‖ := calc
      _ = _ := g
      _ ≤ ((B:ℝ)-a)*((1+a)*‖z‖) := mul_le_mul_of_nonneg_left
        (by nlinarith) (by linarith)
      _ = _ := by ring
    nlinarith [mul_lt_mul_of_pos_right hsmall (by linarith : 0 < ‖z‖)]
  obtain ⟨hp,hm'⟩ := test
  obtain ⟨t0,p2,t1⟩ := hp.newton (show (definingPoly a).natDegree = 3 by rw [hm',deg]) (by decide)
  norm_num [hm',cubicPoly,coeff_C_mul_X_pow,coeff_C,coeff_X_pow] at t0 p2 t1
  refine ⟨a,lo,up,hr,hp,hm',by rw [t1]; ring,?_⟩
  let p (i : ℕ) := ∑ z ∈ conjugates a, z^i
  have p0 : p 0 = 3 := by
    simp [p, ← hp.degree, hm', deg]
  have p1 : p 1 = B := by
    have h := hp.orbit_data.exact_sum 0
    rw [t0] at h
    simpa [p] using h.symm
  have p2' : p 2 = (B:ℂ)^2 := by simpa [p] using p2
  have recu (k : ℕ) : p (k+3) = B*p (k+2) - D*p k := by
    unfold p
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro z hz
    have e := hp.eval_conjugate (hp.mem_conjugates.mp hz)
    simp [hm',cubicPoly] at e
    rw [pow_add,pow_add]
    linear_combination z^k * e
  apply Int.cast_injective (α := ℂ)
  rw [hp.orbit_data.exact_sum]
  push_cast
  change p 9 = _
  have h (n : ℕ) (i : ℕ) (e : n = i+3) : p n = B*p (i+2) - D*p i := e ▸ recu i
  rw [h 9 6 rfl,h 8 5 rfl,h 7 4 rfl,h 6 3 rfl,h 5 2 rfl,h 4 1 rfl,h 3 0 rfl,p2',p1,p0]
  ring

theorem totally_real_cubic :
    ∃ a : ℝ, 2 < a ∧ a < 3 ∧ a^3 - 3*a^2 + 1 = 0 ∧
      Pisot a ∧ definingPoly a = cubicPoly 3 1 ∧ traceAt a 1 = 24 ∧ CompositeProgression a := by
  obtain ⟨a,lo,up,e,hp,hm,t,_⟩ := cubic_data 3 1 (by decide)
  norm_num at lo up e t
  exact ⟨a,lo,up,e,hp,hm,t,hp.progression_mod_nine (by omega)⟩

theorem cubic_mod_twenty_seven (B : ℕ) (hB : 8 ≤ B) (hb : B % 6 = 2) :
    ∃ a : ℝ, (B:ℝ)-1 < a ∧ a < B ∧ a^3 - B*a^2 + 2 = 0 ∧
      Pisot a ∧ definingPoly a = cubicPoly B 2 ∧ traceAt a 1 % 9 = 2 ∧
      traceAt a 2 % 27 = 20 ∧ CompositeProgression a := by
  obtain ⟨a,lo,up,e,hp,hm,t,u⟩ := cubic_data B 2 (Or.inr ⟨hB,rfl⟩)
  norm_num at e t u
  have ar : traceAt a 1 % 9 = 2 ∧ traceAt a 2 % 27 = 20 := by
    rw [t,u]
    have he : (B:ℤ) = (B:ℤ)%27 + 27*((B:ℤ)/27) := by omega
    generalize hk : (B:ℤ) / 27 = k at he
    generalize hm : (B:ℤ) % 27 = m at he
    have hs : m=2 ∨ m=5 ∨ m=8 ∨ m=11 ∨ m=14 ∨ m=17 ∨ m=20 ∨ m=23 ∨ m=26 := by omega
    rw [he]
    rcases hs with h|h|h|h|h|h|h|h|h <;> rw [h] <;> ring_nf <;> constructor <;> omega
  refine ⟨a,lo,up,e,hp,hm,ar.1,ar.2,?_⟩
  by_contra h
  obtain ⟨x,y,hx,hy,_,_,ht,_⟩ := hp.restriction h
  have hlim : PadicInt.toZModPow 3 (tau a) = (traceAt a 2:ZMod (3^3)) := hp.powerTrace.limit.2 2
  rw [ht, map_intCast,ZMod.intCast_eq_intCast_iff_dvd_sub] at hlim
  norm_num at hlim
  omega

/-- Both cubic examples have three real conjugates. The positive small one
dominates the negative one, so the actual correction stabilizes at one. -/
theorem cubic_conjugates {a : ℝ} {B D : ℕ} (ha : Pisot a) (he : definingPoly a = cubicPoly B D)
    (hd : 0 < D) (hb : D + 1 < B) :
    ∃ b c : ℝ, 0 < b ∧ b < c ∧ c < 1 ∧
      conjugates a = {(a:ℂ), (c:ℂ), -(b:ℂ)} ∧ DominantReal a c ∧
      ∀ᶠ j in atTop, correction a j = 1 := by
  classical
  let f (x : ℝ) := x^3-B*x^2+D
  have hD : (0:ℝ) < D := by exact_mod_cast hd
  have hB : (D:ℝ)+1 < B := by exact_mod_cast hb
  have cont : Continuous f := by unfold f; fun_prop
  obtain ⟨u,⟨ul,uu⟩,eu⟩ := intermediate_value_Ioo (by norm_num : (-1:ℝ) ≤ 0)
    cont.continuousOn (show (0:ℝ) ∈ Set.Ioo (f (-1)) (f 0) by unfold f; constructor <;> linarith)
  obtain ⟨c,⟨cl,cu⟩,ec⟩ := intermediate_value_Ioo' (by norm_num : (0:ℝ) ≤ 1)
    cont.continuousOn (show (0:ℝ) ∈ Set.Ioo (f 1) (f 0) by unfold f; constructor <;> linarith)
  have cr (x : ℝ) (hx : f x = 0) : IsConjRoot ℚ (a:ℂ) (x:ℂ) := by
    apply ha.conj_of_eval
    simpa [he,cubicPoly,f] using congrArg Complex.ofReal hx
  have hc := cr _ ec
  have hu := cr _ eu
  have gap : -u < c := by
    unfold f at eu ec
    by_contra! e
    have h : c^2 ≤ u^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h (by linarith : (0:ℝ) ≤ B),
      pow_pos cl 3, pow_pos (neg_pos.mpr uu) 3]
  have x := ha.one_lt
  have ac : (a:ℂ) ≠ c := Complex.ofReal_injective.ne (by linarith)
  have au : (a:ℂ) ≠ u := Complex.ofReal_injective.ne (by linarith)
  have cu' : (c:ℂ) ≠ u := Complex.ofReal_injective.ne (by linarith)
  have roots : conjugates a = {(a:ℂ), (c:ℂ), (u:ℂ)} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      simp only [Finset.mem_insert,Finset.mem_singleton] at hz
      rw [ha.mem_conjugates]
      rcases hz with rfl|rfl|rfl
      · exact .refl
      · exact hc
      · exact hu
    rw [← ha.degree,he,cubicPoly,natDegree_add_C,natDegree_sub_eq_left_of_natDegree_lt,
      natDegree_X_pow]
    · simp [ac,au,cu']
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by simp)
  have dom : DominantReal a c := by
    refine ⟨hc,by linarith,fun z hz hn hn' => ?_⟩
    have h := ha.mem_conjugates.mpr hz
    simp [roots,hn,hn'] at h
    rw [h,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_neg uu,abs_of_pos cl]
    exact gap
  refine ⟨-u,c,neg_pos.mpr uu,gap,cu,by simpa using roots,dom,?_⟩
  simpa [realChoice,cl] using ha.real_correction dom

/-- For the cubic family the parity and the true correction agree on the tail. -/
theorem cubic_parity {a : ℝ} {B : ℕ} (ha : Pisot a) (he : definingPoly a = cubicPoly B 2)
    (hb : B % 6 = 2) (j : ℕ) : parityChoice (traceAt a j) = 1 := by
  have h : (2:ℤ) ∣ traceAt a j := by
    apply ha.trace_dvd_of_roots 2 Nat.prime_two _ j
    intro J hJ h2 x hx
    norm_num at h2
    have hBJ : (B:𝓞 ℂ) ∈ J := by
      obtain ⟨k,hk⟩ := (show 2 ∣ B by omega)
      rw [hk,Nat.cast_mul,Nat.cast_ofNat]
      exact J.mul_mem_right _ h2
    apply hJ.isPrime.mem_of_pow_mem 3
    simp [he,cubicPoly,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow] at hx
    rw [show x^3 = B*x^2-2 by linear_combination hx]
    exact J.sub_mem (J.mul_mem_right _ hBJ) h2
  unfold parityChoice
  omega

end PisotFloors
