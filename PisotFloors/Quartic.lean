module

public import PisotFloors.Newton

open Polynomial Filter NumberField Topology
open scoped ComplexConjugate

@[expose] public section
noncomputable section
namespace PisotFloors

def quarticPoly : ℤ[X] := X^4 - C 2 * X^3 - X - 1

private theorem quartic_outer_real {z : ℂ} (hz : z^4 - 2*z^3-z-1 = 0)
    (h : 1 ≤ ‖z‖) : 0 < z.re ∧ z.im = 0 := by
  have he : z^3*(z-2) = z+1 := by linear_combination hz
  have hlen : ‖z-2‖ ≤ 2 := by
    have e := congrArg norm he
    rw [norm_mul,norm_pow] at e
    have f := norm_add_le z 1
    rw [norm_one] at f
    apply le_of_mul_le_mul_left _ (pow_pos (by linarith : 0 < ‖z‖) 3)
    rw [e]
    linarith [le_self_pow₀ h (by decide : 3 ≠ 0)]
  have hr : 0 < z.re := by
    have t := Complex.normSq_sub z 2
    rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at t
    norm_num at t
    nlinarith [norm_nonneg (z-2)]
  refine ⟨hr,?_⟩
  have e : (Complex.normSq z:ℂ)^3 * (z-2) = (z+1) * (conj z)^3 := by
    rw [← Complex.mul_conj, mul_pow, mul_right_comm, he]
  have f := congrArg Complex.im e
  rw [← Complex.ofReal_pow,Complex.mul_im] at f
  norm_num [pow_succ,Complex.mul_re,Complex.mul_im] at f
  have g : z.im * ((Complex.normSq z)^3 + 2*z.re*Complex.normSq z +
      3*z.re^2 - z.im^2) = 0 := by
    rw [Complex.normSq_apply] at f ⊢
    linear_combination f
  have h1 : 1 ≤ Complex.normSq z := by rw [Complex.normSq_eq_norm_sq]; nlinarith
  have h2 := le_self_pow₀ h1 (by decide : 3 ≠ 0)
  have h3 := Complex.normSq_apply z
  have h4 : 0 < (Complex.normSq z)^3 + 2*z.re*Complex.normSq z +
      3*z.re^2 - z.im^2 := by nlinarith
  exact (mul_eq_zero.mp g).resolve_right h4.ne'

private theorem quartic_small {a : ℝ} (ha : 2 < a) (ea : a^4-2*a^3-a-1 = 0)
    {z : ℂ} (hz : z^4-2*z^3-z-1 = 0) (hne : z ≠ (a:ℂ)) : ‖z‖ < 1 := by
  by_contra! h
  obtain ⟨hp,hi⟩ := quartic_outer_real hz h
  have e : z = (z.re:ℂ) := Complex.ext rfl hi
  have ex : z.re^4-2*z.re^3-z.re-1 = 0 := by
    conv at hz => rw [e]
    exact_mod_cast hz
  have g : 2 < z.re := by
    by_contra! hl
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (pow_pos hp 3).le (sub_nonpos.mpr hl)]
  have he : (z.re-a)*(z.re^3-1+(z.re^2+z.re*a+a^2)*(a-2)) = 0 := by
    linear_combination ex-ea
  have t : 0 < z.re^3-1 := sub_pos.mpr (one_lt_pow₀ (by linarith : 1 < z.re) (by decide))
  have b : 0 < a := by linarith
  have pos := add_pos t (mul_pos (by positivity : 0 < z.re^2+z.re*a+a^2) (sub_pos.mpr ha))
  exact hne (e.trans (congrArg Complex.ofReal (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right pos.ne'))))

private theorem quartic_tau {a : ℝ} (ha : Pisot a) (he : definingPoly a = quarticPoly) :
    tau a = 2 := by
  let Q : ℤ[X] := (X+1)*(X-1)^3
  have hQ : Q.Monic := by
    simpa [Q] using (monic_X_add_C (1:ℤ)).mul ((monic_X_sub_C (1:ℤ)).pow 3)
  have ht : PowerTrace Q (fun _ => 2) := by
    refine ⟨(-1) ::ₘ 1 ::ₘ 1 ::ₘ 1 ::ₘ 0,?_,fun j => ?_⟩
    · simp [rootProduct,Q,Polynomial.map_add,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow]
      left; ring
    · have h : Odd (3^j : ℕ) := Odd.pow (by decide : Odd 3)
      simp [h.neg_one_pow]
      ring
  have hm : modThree (definingPoly a) = modThree Q := by
    have h : (3:(ZMod 3)[X]) = 0 := by
      simpa only [map_ofNat,map_zero] using congrArg (C (R := ZMod 3)) (by decide : (3:ZMod 3) = 0)
    simp [modThree,Q,he,quarticPoly,Polynomial.map_sub,Polynomial.map_add,Polynomial.map_mul,
      Polynomial.map_pow,map_ofNat]
    linear_combination -X*h
  exact (ha.powerTrace.limit_eq ht ha.monic hQ hm).trans (tendsto_nhds_unique ht.limit.1 (by simp))

private theorem quartic_parity {a : ℝ} (ha : Pisot a) (he : definingPoly a = quarticPoly)
    (h1 : traceAt a 1 = 11) (j : ℕ) (hj : 1 ≤ j) : parityChoice (traceAt a j) = 0 := by
  let I : Ideal ℤ := Ideal.span {(2:ℤ)}
  have hI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp Nat.prime_two).irreducible
  let : CharZero (𝓞 ℂ) := inferInstanceAs (CharZero (integralClosure ℤ ℂ))
  let : Algebra.IsIntegral ℤ (𝓞 ℂ) := ⟨fun x => RingOfIntegers.isIntegral x⟩
  obtain ⟨J,hJ,hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 ℂ) I
  let R := (𝓞 ℂ) ⧸ J
  let f : 𝓞 ℂ →+* R := Ideal.Quotient.mk J
  have char : CharP R 2 := by
    apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
    have h : (2:𝓞 ℂ) ∈ J := by
      have g := (Ideal.mem_of_liesOver J I 2).mp (Ideal.mem_span_singleton.mpr (dvd_refl _))
      simpa [map_ofNat] using g
    simpa only [map_ofNat,Nat.cast_ofNat] using (Ideal.Quotient.eq_zero_iff_mem.mpr h)
  have zero : (2:R) = 0 := by simpa using (CharP.cast_eq_zero R 2)
  obtain ⟨s,hprod,ht⟩ := ha.powerTrace
  have root (x) (hx : x ∈ s) : (f x)^16 = f x := by
    have hr : eval x (rootProduct s) = 0 := by
      rw [rootProduct,eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,by simp⟩)
    rw [hprod,he] at hr
    simp [quarticPoly,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow] at hr
    have h := congrArg f hr
    simp only [map_sub,map_mul,map_pow,map_ofNat,map_zero,map_one,zero,zero_mul,sub_zero] at h
    have hh : f x ^ 4 = f x + 1 := by
      rw [← sub_eq_iff_eq_add, ← sub_eq_zero]
      linear_combination h
    have g := congrArg (iterateFrobenius R 2 2) hh
    rw [map_add,map_one,iterateFrobenius_def,iterateFrobenius_def,← pow_mul] at g
    change f x ^ 16 = f x ^ 4 + 1 at g
    rw [g,hh,add_assoc,one_add_one_eq_two,zero,add_zero]
  have step (i : ℕ) (hi : 1 ≤ i) : (traceAt a (i+1):R) = (traceAt a i:R) := by
    have sum (k : ℕ) : (traceAt a k:R) =
        (s.map (fun x => f x ^ (3^k : ℕ))).sum := by
      simpa only [map_intCast,map_multiset_sum,Multiset.map_map,Function.comp_def,map_pow]
        using congrArg f (ht k)
    let φ := iterateFrobenius R 2 3
    conv_rhs => rw [← map_intCast φ]
    rw [sum,sum,map_multiset_sum,Multiset.map_map]
    refine congrArg Multiset.sum (Multiset.map_congr rfl ?_)
    intro x hx
    change f x ^ (3^(i+1) : ℕ) = iterateFrobenius R 2 3 (f x ^ (3^i : ℕ))
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have u : f x ^ 9 = f x ^ 24 := by
      rw [show 24 = 16+8 by decide, pow_add, root _ hx, ← pow_succ']
    rw [iterateFrobenius_def, ← pow_mul, pow_succ, pow_succ]
    convert congrArg (fun y : R => y ^ (3^k : ℕ)) u using 1 <;> simp only [← pow_mul] <;> ring_nf
  have hj' : (traceAt a j:R) = (traceAt a 1:R) := by
    induction j, hj using Nat.le_induction with
    | base => rfl
    | succ i h ih => exact (step i h).trans ih
  have dv : (2:ℤ) ∣ traceAt a j - traceAt a 1 := by
    rw [← Ideal.mem_span_singleton]
    change traceAt a j - traceAt a 1 ∈ I
    rw [Ideal.mem_of_liesOver J I, ← Ideal.Quotient.eq_zero_iff_mem]
    simp only [eq_intCast,Int.cast_sub]
    exact sub_eq_zero.mpr hj'
  unfold parityChoice
  omega

theorem parity_obstruction :
    ∃ a : ℝ, 2 < a ∧ a < 5/2 ∧ a^4 - 2*a^3-a-1 = 0 ∧
      Pisot a ∧ definingPoly a = quarticPoly ∧ traceAt a 1 = 11 ∧
      (∀ j ≥ 1, parityChoice (traceAt a j) = 0) ∧ tau a = 2 ∧ CompositeProgression a := by
  let f (x : ℝ) := x^4-2*x^3-x-1
  obtain ⟨a,⟨lo,up⟩,e⟩ := intermediate_value_Ioo (by norm_num : (2:ℝ) ≤ 5/2)
    (show ContinuousOn f _ from (by unfold f; fun_prop : Continuous f).continuousOn)
    (show (0:ℝ) ∈ Set.Ioo (f 2) (f (5/2)) by norm_num [f])
  unfold f at e
  have hm : quarticPoly.Monic ∧ quarticPoly.natDegree = 4 := by
    have d : (C (2:ℤ)*X^3 + X + 1).natDegree < (X^4:ℤ[X]).natDegree := by
      rw [natDegree_X_pow]
      apply (natDegree_add_le _ _).trans_lt
      refine max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_
      · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
      · simp
      · simp
    rw [quarticPoly,sub_sub,sub_sub,← add_assoc]
    exact ⟨(monic_X_pow 4).sub_of_left (degree_lt_degree d),
      (natDegree_sub_eq_left_of_natDegree_lt d).trans (natDegree_X_pow 4)⟩
  have test : Pisot a ∧ definingPoly a = quarticPoly := by
    apply pisot_of_root_test (by linarith) _ hm.1
    · norm_num [quarticPoly]
    · simpa [quarticPoly,map_ofNat] using congrArg Complex.ofReal e
    · have h : 4*a^3-2*(3*a^2)-1 ≠ 0 := by
        have hh := mul_pos (by linarith : 0 < a-2) (by positivity : 0 < a^2)
        nlinarith
      simpa [quarticPoly,derivative_mul,derivative_X_pow,map_ofNat] using Complex.ofReal_ne_zero.mpr h
    · intro z hz
      apply quartic_small lo e
      simpa [quarticPoly,map_ofNat] using hz
  obtain ⟨hp,he⟩ := test
  have t := (hp.newton (he ▸ hm.2 : (definingPoly a).natDegree = 4) (by decide)).2.2
  norm_num [he,quarticPoly,coeff_X_pow,coeff_C_mul_X_pow,coeff_X,coeff_one] at t
  have par := quartic_parity hp he t
  refine ⟨a,lo,up,e,hp,he,t,par,quartic_tau hp he,?_⟩
  by_contra hn
  obtain ⟨x,y,hx,hy,h,he',_⟩ := hp.restriction hn
  obtain ⟨j,hj,hc⟩ := ((eventually_ge_atTop 1).and he').exists
  have := par j hj
  omega

/-- The real proper conjugate is negative. The nonreal pair is larger in modulus. -/
theorem quartic_conjugates {a : ℝ} (ha : Pisot a) (he : definingPoly a = quarticPoly)
    (hu : a < 5/2) :
    ∃ (b : ℝ) (z : ℂ), 1/2 < b ∧ b < 3/5 ∧ z.im ≠ 0 ∧
      conjugates a = {(a:ℂ), -(b:ℂ), z, conj z} ∧
      ‖z‖^2 = 1 / (a*b) ∧ b < ‖z‖ ∧ ‖z‖ < 1 ∧ DominantPair a := by
  classical
  let g (t : ℝ) := t^4+2*t^3+t-1
  obtain ⟨b,⟨bl,bu⟩,eb⟩ := intermediate_value_Ioo (by norm_num : (1:ℝ)/2 ≤ 3/5)
    (show ContinuousOn g _ from (by unfold g; fun_prop : Continuous g).continuousOn)
    (show (0:ℝ) ∈ Set.Ioo (g (1/2)) (g (3/5)) by norm_num [g])
  have ha' := ha.one_lt
  have bp : 0 < b := by linarith
  have ab : (a:ℂ) ≠ -(b:ℂ) := by
    rw [← Complex.ofReal_neg]
    exact Complex.ofReal_injective.ne (by linarith)
  have hb : IsConjRoot ℚ (a:ℂ) (-(b:ℂ)) := by
    apply ha.conj_of_eval
    simp [he,quarticPoly,map_ofNat]
    have eb' : (b:ℂ)^4+2*(b:ℂ)^3+b-1 = 0 := by unfold g at eb; exact_mod_cast eb
    linear_combination eb'
  have card : (conjugates a).card = 4 := by
    rw [← ha.degree,he,quarticPoly,sub_sub,sub_sub,← add_assoc,
      natDegree_sub_eq_left_of_natDegree_lt,natDegree_X_pow]
    apply (natDegree_add_le _ _).trans_lt
    refine max_lt ((natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)) ?_
    · exact (natDegree_C_mul_le _ _).trans_lt (by simp)
    · simp
    · simp
  obtain ⟨z,hz,hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({(a:ℂ), -(b:ℂ)} : Finset ℂ).card < (conjugates a).card by simp [ab,card])
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  have hc := ha.mem_conjugates.mp hz
  have hs := ha.small _ hc hn.1
  have hi : z.im ≠ 0 := by
    intro h
    have ez : z = (z.re:ℂ) := Complex.ext rfl h
    have hz' := ha.eval_conjugate hc
    simp [he,quarticPoly,map_ofNat] at hz'
    rw [ez] at hz'
    have eq : z.re^4-2*z.re^3-z.re-1 = 0 := by exact_mod_cast hz'
    have neg : z.re < 0 := by
      by_contra! hpos
      have hl := (Complex.re_le_norm z).trans_lt hs
      linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hpos 3)
        (show z.re-2 ≤ 0 by linarith)]
    have eg : g (-z.re) = 0 := by unfold g; linarith
    have mono : StrictMonoOn g (Set.Ici 0) := by
      intro x hx y _ hxy
      unfold g
      linarith [pow_le_pow_left₀ (Set.mem_Ici.mp hx) hxy.le 4,
        pow_le_pow_left₀ (Set.mem_Ici.mp hx) hxy.le 3]
    have em := mono.injOn (Set.mem_Ici.mpr (neg_pos.mpr neg).le) (Set.mem_Ici.mpr bp.le)
      (eg.trans eb.symm)
    apply hn.2
    rw [ez,← Complex.ofReal_neg,show z.re = -b by linarith]
  have hcz : IsConjRoot ℚ (a:ℂ) (conj z) :=
    hc.trans (isConjRoot_of_algEquiv _ (Complex.conjAe.restrictScalars ℚ))
  have az : (a:ℂ) ≠ z := Ne.symm hn.1
  have bz : -(b:ℂ) ≠ z := Ne.symm hn.2
  have ac : (a:ℂ) ≠ conj z := fun e => az (by simpa using congrArg (starRingEnd ℂ) e)
  have bc : -(b:ℂ) ≠ conj z := fun e => bz (by simpa using congrArg (starRingEnd ℂ) e)
  have zc : z ≠ conj z := fun e => hi (Complex.conj_eq_iff_im.mp e.symm)
  have roots : conjugates a = {(a:ℂ), -(b:ℂ), z, conj z} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      simp only [Finset.mem_insert,Finset.mem_singleton] at hy
      rw [ha.mem_conjugates]
      rcases hy with rfl|rfl|rfl|rfl
      · exact .refl
      · exact hb
      · exact hc
      · exact hcz
    simp [card,ab,az,bz,ac,bc,zc]
  have prod : 1 = a * (b * (‖z‖ * ‖z‖)) := by
    have e := congrArg (fun P : ℂ[X] => ‖eval 0 P‖) ha.factor
    simpa [he,quarticPoly,roots,ab,az,bz,ac,bc,zc,Polynomial.map_sub,Polynomial.map_mul,
      Polynomial.map_pow,norm_mul,Real.norm_eq_abs,abs_of_pos bp,
      abs_of_pos (zero_lt_one.trans ha')] using e
  have gap : b < ‖z‖ := by
    by_contra! h
    have h1 : ‖z‖ * ‖z‖ ≤ (3/5:ℝ)*(3/5) := mul_self_le_mul_self (norm_nonneg _) (h.trans bu.le)
    have h2 := mul_le_mul bu.le h1 (by positivity) (by norm_num)
    linarith [mul_le_mul hu.le h2 (by positivity) (by norm_num)]
  refine ⟨b,z,bl,bu,hi,roots,?_,gap,hs,z,hc,hi,?_⟩
  · rw [eq_div_iff (mul_pos (zero_lt_one.trans ha') bp).ne']
    linarith
  intro y hy hne
  have m := ha.mem_conjugates.mpr hy
  simp [roots,hne] at m
  rcases m with rfl|rfl|rfl
  · simpa [Real.norm_eq_abs,abs_of_pos bp] using gap.le
  · exact le_rfl
  · simp

end PisotFloors
