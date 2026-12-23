module

public import PisotFloors.SparseRoots
public import PisotFloors.Main

open Polynomial Filter NumberField Topology

@[expose] public section
noncomputable section
namespace PisotFloors

variable {a : ℝ} {d A : ℕ}

private theorem negative_is_unique {z y : ℂ} {B : ℝ} {n : ℕ}
    (hb : 0 < B) (hz : z^n*(z-B) = (A:ℂ)) (hy : y^n*(y-B) = (A:ℂ))
    (hi : z.im = 0) (hr : z.re < 0) (hle : ‖y‖ ≤ ‖z‖) : y = z := by
  have hn : z ≠ 0 := fun h => by simp [h] at hr
  have hz' : ‖z‖ = -z.re := by
    have e : z = (z.re:ℂ) := Complex.ext rfl hi
    conv_lhs => rw [e,Complex.norm_real, Real.norm_eq_abs,abs_of_neg hr]
  have hd : ‖z-(B:ℂ)‖ = ‖z‖ + B := by
    have e : z - B = ((z.re-B:ℝ):ℂ) := by
      rw [Complex.ofReal_sub, ← show z = (z.re:ℂ) from Complex.ext rfl hi]
    rw [e,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith),hz']
    ring
  have he := congrArg norm (hz.trans hy.symm)
  rw [norm_mul,norm_mul,norm_pow,norm_pow,hd] at he
  have p := pow_le_pow_left₀ (norm_nonneg y) hle n
  have lb : ‖z‖ + B ≤ ‖y-(B:ℂ)‖ := by
    apply le_of_mul_le_mul_left _ (pow_pos (norm_pos_iff.mpr hn) n)
    rw [he]
    exact mul_le_mul_of_nonneg_right p (norm_nonneg _)
  have up := norm_sub_le y (B:ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at up
  have eq : ‖y‖ = ‖z‖ := by linarith
  have len : ‖y-(B:ℂ)‖ = ‖z‖+B := by linarith
  have f := Complex.normSq_sub y (B:ℂ)
  simp only [Complex.normSq_eq_norm_sq, len, eq, Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb,
    Complex.conj_ofReal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at f
  have er : y.re = z.re := by
    rw [hz'] at f
    apply mul_right_cancel₀ hb.ne'
    linarith
  have g := Complex.normSq_eq_norm_sq y
  rw [Complex.normSq_apply,eq,hz',er] at g
  exact Complex.ext er (by rw [hi]; nlinarith)

theorem sparse_dominant (hd : 3 ≤ d) (hA : 1 ≤ A) (ha : Pisot a)
    (he : definingPoly a = sparsePoly d A) : DominantPair a := by
  classical
  let S := (conjugates a).erase (a:ℂ)
  have hc : 1 < S.card := by
    rw [Finset.card_erase_of_mem (ha.mem_conjugates.mpr .refl), ← ha.degree, he,
      (sparse_degree hd A).2]
    omega
  obtain ⟨z,hz,hm⟩ := S.exists_max_image (fun x => ‖x‖) (Finset.card_pos.mp (by omega))
  have eq (x : ℂ) (hx : x ∈ S) :
      x^(d-1)*(x-((2*(A:ℝ):ℝ):ℂ)) = (A:ℂ) := by
    have h := ha.eval_conjugate (ha.mem_conjugates.mp (Finset.mem_erase.mp hx).2)
    simpa [he,sparsePoly,map_ofNat,sub_eq_zero] using h
  have hne := (Finset.mem_erase.mp hz).1
  have hcon := ha.mem_conjugates.mp (Finset.mem_erase.mp hz).2
  refine ⟨z,hcon,?_,fun x hx hn => hm x (Finset.mem_erase.mpr ⟨hn,ha.mem_conjugates.mpr hx⟩)⟩
  intro hi
  obtain ⟨y,hy,hyz⟩ := Finset.exists_mem_ne hc z
  have hp : (1:ℝ) ≤ A := by exact_mod_cast hA
  apply hyz
  refine negative_is_unique (by linarith) (eq z hz) (eq y hy) hi ?_ (hm y hy)
  have hlt := (Complex.re_le_norm z).trans_lt (ha.small z hcon hne)
  by_contra! h
  have e : z = (z.re:ℂ) := Complex.ext rfl hi
  have f := eq z hz
  rw [e] at f
  have g : z.re^(d-1)*(z.re-2*A) = A := by exact_mod_cast f
  have := mul_nonpos_of_nonneg_of_nonpos (pow_nonneg h (d-1)) (by linarith : z.re-2*A ≤ 0)
  linarith

theorem sparse_tau_zero (hd : 3 ≤ d) (hA : 3 ∣ A) (ha : Pisot a)
    (he : definingPoly a = sparsePoly d A) : tau a = 0 := by
  have zero : PowerTrace (X^d) (fun _ => 0) := by
    apply powerTrace_of_roots _ (monic_X_pow d)
    intro j
    simp only [Polynomial.map_pow,map_X,roots_X_pow,Int.cast_zero]
    symm
    apply Multiset.sum_eq_zero
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    have hy' : y = 0 := by simpa [show d ≠ 0 by omega] using hy
    rw [hy',zero_pow (by positivity : (3:ℕ)^j ≠ 0)]
  have hm : (definingPoly a).map (Int.castRingHom (ZMod 3)) =
      (X^d : ℤ[X]).map (Int.castRingHom (ZMod 3)) := by
    have e : (A:ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff A 3).mpr hA
    have z : (A : (ZMod 3)[X]) = 0 := by simpa using congrArg (C (R := ZMod 3)) e
    simp [he,sparsePoly,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,z,
      ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]
  exact (ha.powerTrace.limit_eq zero ha.monic (monic_X_pow d) hm).trans
    (tendsto_nhds_unique zero.limit.1 (by simp))

theorem sparse_prime_dvd (hd : 3 ≤ d) (ha : Pisot a) (he : definingPoly a = sparsePoly d A)
    (p : ℕ) (hp : p.Prime) (hA : p ∣ A) (j : ℕ) : (p:ℤ) ∣ traceAt a j := by
  apply ha.trace_dvd_of_roots p hp _ j
  intro J hJ hpJ x hr
  have hAJ : (A:𝓞 ℂ) ∈ J := by
    obtain ⟨k,hk⟩ := hA
    rw [hk,Nat.cast_mul]
    exact J.mul_mem_right _ hpJ
  rw [he] at hr
  simp [sparsePoly,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,
    sub_eq_zero] at hr
  apply hJ.isPrime.mem_of_pow_mem d
  rw [show d = d-1+1 by omega] -- rewrite the outer exponent only
  rw [pow_succ, show x^(d-1)*x = A + (x^(d-1)*2)*(A:𝓞 ℂ) by linear_combination hr]
  exact J.add_mem hAJ (J.mul_mem_left _ hAJ)


/-- With even traces the uncorrected subsequence contains only even floors. -/
theorem Pisot.even_often (ha : Pisot a) (hd : DominantPair a)
    (ht : ∀ j, (2:ℤ) ∣ traceAt a j) :
    {j : ℕ | 1 ≤ j ∧ 1 < floorAt a j ∧ ¬ (floorAt a j).Prime ∧ 2 ∣ floorAt a j}.Infinite := by
  intro h
  obtain ⟨B,hB⟩ := h.bddAbove
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_gt_atTop B).and (ha.floor_eq.and (floor_large ha.one_lt 2)))
  obtain ⟨j,hj,hs⟩ := (ha.orbit_data.visits hd N).2
  obtain ⟨hb,hf,hbig⟩ := hN j hj
  change 2 < floorAt a j at hbig
  rw [correction,ite_eq_right hs.not_gt,sub_zero] at hf
  have even : 2 ∣ floorAt a j := by
    have e : (2:ℤ) ∣ (floorAt a j:ℤ) := hf.symm ▸ ht j
    exact_mod_cast e
  have np : ¬ (floorAt a j).Prime := by
    intro hq
    rcases (Nat.dvd_prime hq).mp even with e|e <;> omega
  exact hb.not_ge (hB (show j ∈ _ from ⟨by omega,by omega,np,even⟩))

/-- Each block of d powers contributes a factor A in the ring of algebraic
integers. The power sum is rational, so the divisibility descends to ℤ. -/
theorem Pisot.power_dvd_trace (ha : Pisot a) (hA : 1 ≤ A) {R : ℤ[X]}
    (he : definingPoly a = X^d - C (A:ℤ) * R) (j : ℕ) :
    (A:ℤ)^((3:ℕ)^j/d) ∣ traceAt a j := by
  let k := (3:ℕ)^j/d
  have ht : (A:𝓞 ℂ)^k ∣ (traceAt a j : 𝓞 ℂ) := by
    obtain ⟨s,hp,hs⟩ := ha.powerTrace
    rw [hs]
    refine Multiset.sum_induction (fun x => (A:𝓞 ℂ)^k ∣ x) _ (fun _ _ => dvd_add) (dvd_zero _) ?_
    intro u hu
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hu
    have hr : eval x (rootProduct s) = 0 := by
      rw [rootProduct,eval_multiset_prod, Multiset.map_map]
      exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,by simp⟩)
    rw [hp,he] at hr
    have hx' : (A:𝓞 ℂ) ∣ x ^ d := by
      refine ⟨eval x (R.map (Int.castRingHom (𝓞 ℂ))), ?_⟩
      simpa [Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,sub_eq_zero] using hr
    refine (pow_dvd_pow_of_dvd hx' k).trans ?_
    rw [← pow_mul]
    exact pow_dvd_pow x (Nat.mul_div_le (3^j) d)
  obtain ⟨x,hx⟩ := ht
  have e : (traceAt a j:ℂ) = (A:ℂ)^k * (x:ℂ) := by
    simpa only [map_intCast, map_mul, map_pow, map_natCast, RingOfIntegers.coe_eq_algebraMap]
      using congrArg (algebraMap (𝓞 ℂ) ℂ) hx
  have h : 0 < A := hA
  have hc : algebraMap ℚ ℂ ((traceAt a j:ℚ) / A^k) = (x:ℂ) := by
    rw [map_div₀, map_intCast, map_pow, map_natCast]
    rw [div_eq_iff (pow_ne_zero _ (by exact_mod_cast h.ne' : (A:ℂ) ≠ 0)), e, mul_comm]
  have hi : IsIntegral ℤ ((traceAt a j:ℚ)/A^k) := by
    apply (isIntegral_algebraMap_iff (B := ℂ)).mp
    rw [hc]
    exact x.2
  obtain ⟨y,hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
  rw [eq_div_iff (by positivity), mul_comm, eq_intCast] at hy
  exact ⟨y, by exact_mod_cast hy.symm⟩

/-- Both trace choices occur after every index. -/
theorem Pisot.trace_choices (ha : Pisot a) (hd : DominantPair a) (N : ℕ) :
    (∃ j ≥ N, (floorAt a j : ℤ) = traceAt a j) ∧
    (∃ j ≥ N, (floorAt a j : ℤ) + 1 = traceAt a j) := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ((eventually_ge_atTop N).and ha.floor_eq)
  obtain ⟨⟨i,hi,hs⟩,⟨j,hj,hv⟩⟩ := ha.orbit_data.visits hd M
  obtain ⟨hine,he⟩ := hM i hi
  obtain ⟨hjne,hf⟩ := hM j hj
  rw [correction,ite_eq_left hs] at he
  rw [correction,ite_eq_right hv.not_gt,sub_zero] at hf
  exact ⟨⟨j,hjne,hf⟩,i,hine,by omega⟩

/-- Theorem 1.2. The correction oscillates, so both residues recur
even as the power of A in the modulus grows. -/
theorem Pisot.power_choices (ha : Pisot a) (hA : 1 ≤ A) {R : ℤ[X]}
    (he : definingPoly a = X^d - C (A:ℤ) * R) (dom : DominantPair a) :
    (∀ᶠ j in atTop, A^(3^j/d) ∣ floorAt a j ∨ A^(3^j/d) ∣ floorAt a j + 1) ∧
    ∀ N : ℕ, (∃ j ≥ N, A^(3^j/d) ∣ floorAt a j) ∧
      ∃ j ≥ N, A^(3^j/d) ∣ floorAt a j + 1 := by
  have hv := ha.power_dvd_trace hA he
  constructor
  · filter_upwards [ha.floor_eq] with j hj
    have h := hv j
    rcases correction_cases a j with hc|hc
    · rw [hc,sub_zero] at hj
      rw [← hj] at h
      left
      exact_mod_cast h
    · rw [hc] at hj
      rw [← (eq_sub_iff_add_eq.mp hj)] at h
      right
      exact_mod_cast h
  intro N
  obtain ⟨⟨i,hi,hf⟩,⟨j,hj,hg⟩⟩ := ha.trace_choices dom N
  have h := hv i
  have k := hv j
  rw [← hf] at h
  rw [← hg] at k
  exact ⟨⟨i,hi,by exact_mod_cast h⟩,j,hj,by exact_mod_cast k⟩

/-- Corollary 5.1. Nonreal dominance and both trace choices hold for all
positive A. Evenness and the 3-adic limit require separate divisibilities. -/
theorem sparse_family (d A : ℕ) (hd : 3 ≤ d) (hA : 1 ≤ A) :
    ∃ a : ℝ, 2*A < a ∧ a < 2*A+1 ∧ a^(d-1)*(a-2*A) = A ∧
      (∀ b : ℝ, 0 < b → b^(d-1)*(b-2*A) = A → b = a) ∧
      Pisot a ∧ definingPoly a = sparsePoly d A ∧ (definingPoly a).natDegree = d ∧
      DominantPair a ∧
      {j : ℕ | 1 ≤ j ∧ 1 < floorAt a j ∧ ¬ (floorAt a j).Prime}.Infinite ∧
      (∀ j : ℕ, (A:ℤ)^(3^j/d) ∣ traceAt a j) ∧
      (∀ N : ℕ, (∃ j ≥ N, A^(3^j/d) ∣ floorAt a j) ∧
        ∃ j ≥ N, A^(3^j/d) ∣ floorAt a j + 1) ∧
      (3 ∣ A → tau a = 0) ∧
      (2 ∣ A →
        {j : ℕ | 1 ≤ j ∧ 1 < floorAt a j ∧ ¬ (floorAt a j).Prime ∧ 2 ∣ floorAt a j}.Infinite ∧
        (∀ j, parityChoice (traceAt a j) = 1) ∧
        ∀ p : ℕ, p.Prime → p ∣ A → ∀ j : ℕ, ¬ (p:ℤ) ∣
          traceAt a j - parityChoice (traceAt a j)) := by
  obtain ⟨a,hlo,hhi,he⟩ := sparse_exists hd hA
  obtain ⟨ha,hm⟩ := sparse_pisot hd hA (by linarith [Nat.cast_pos (α := ℝ) |>.mpr hA] : 0 < a) he
  have dom := sparse_dominant hd hA ha hm
  have hs : definingPoly a = X^d - C (A:ℤ) * (1 + 2 * X^(d-1)) := by
    rw [hm,sparsePoly,map_mul,map_ofNat]
    conv_rhs => rw [show X^d = X^(d-1)*X from by
      rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ d)]]
    ring
  have hv := ha.power_dvd_trace hA hs
  refine ⟨a,hlo,hhi,he,?_,ha,hm,hm.symm ▸ (sparse_degree hd A).2,dom,
    pisot_composite a ha.one_lt ha.integral ha.small dom, hv, (ha.power_choices hA hs dom).2,
    fun h => sparse_tau_zero hd h ha hm, ?_⟩
  · intro b hb he'
    obtain ⟨hb',hm'⟩ := sparse_pisot hd hA hb he'
    by_contra hn
    have hcon : IsConjRoot ℚ (a:ℂ) (b:ℂ) := by
      have ia : IsIntegral ℤ (a:ℂ) := ha.integral.algebraMap
      have ib : IsIntegral ℤ (b:ℂ) := hb'.integral.algebraMap
      unfold IsConjRoot
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ia,
        minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ib]
      exact congrArg _ (hm.trans hm'.symm)
    have h := ha.small _ hcon (Complex.ofReal_injective.ne hn)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hb] at h
    exact hb'.one_lt.not_gt h
  · intro h2
    have ev := sparse_prime_dvd hd ha hm _ Nat.prime_two h2
    have parity (j) : parityChoice (traceAt a j) = 1 := by
      have := ev j
      unfold parityChoice
      omega
    refine ⟨ha.even_often dom ev, parity, ?_⟩
    intro p hq hdiv j h
    rw [parity] at h
    have hone := dvd_sub (sparse_prime_dvd hd ha hm _ hq hdiv j) h
    rw [sub_sub_cancel] at hone
    have h1 : p ∣ 1 := by exact_mod_cast hone
    exact hq.ne_one (Nat.eq_one_of_dvd_one h1)

/-- In every degree the odd candidate can avoid any prescribed finite set of primes. -/
theorem sparse_avoidance (d : ℕ) (hd : 3 ≤ d) (S : Finset ℕ) (hs : ∀ p ∈ S, Nat.Prime p) :
    ∃ a : ℝ, Pisot a ∧ (definingPoly a).natDegree = d ∧ DominantPair a ∧
      {j : ℕ | 1 ≤ j ∧ 1 < floorAt a j ∧ ¬ (floorAt a j).Prime ∧ 2 ∣ floorAt a j}.Infinite ∧
      (∀ j, parityChoice (traceAt a j) = 1) ∧ tau a = 0 ∧
      ∀ p ∈ S, ∀ j : ℕ, ¬ (p:ℤ) ∣ traceAt a j - parityChoice (traceAt a j) := by
  let A := 6 * ∏ p ∈ S, p
  have hp : 0 < A := Nat.mul_pos (by decide) (Finset.prod_pos (fun p h => (hs p h).pos))
  obtain ⟨a,_,_,_,_,ha,_,deg,dom,_,_,_,ht,he⟩ := sparse_family d A hd hp
  have h6 : 6 ∣ A := dvd_mul_right _ _
  have lim := ht ((by decide : 3 ∣ 6).trans h6)
  obtain ⟨inf,parity,avoid⟩ := he ((by decide : 2 ∣ 6).trans h6)
  refine ⟨a,ha,deg,dom,inf,parity,lim,fun p h => avoid p (hs p h) ?_⟩
  exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun x => x) h) _

end PisotFloors
