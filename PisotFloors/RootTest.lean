module

public import PisotFloors.Criterion

open Polynomial NumberField

@[expose] public section
noncomputable section
namespace PisotFloors

private theorem product_small (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (s ≠ 0 → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons z s ih =>
    have e := (ih fun y hy => h _ (Multiset.mem_cons_of_mem hy)).1
    have b : ‖z‖ * ‖s.prod‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) e).trans_lt (h z (by simp))
    rw [Multiset.prod_cons, norm_mul]
    exact ⟨b.le,fun _ => b⟩

private theorem factor_one (P : ℤ[X]) (hm : P.Monic) (hz : P.eval 0 ≠ 0)
    (hs : ∀ z : ℂ, aeval z P = 0 → ‖z‖ < 1) : P = 1 := by
  let Q := P.map (algebraMap ℤ ℂ)
  have hq : Q.Monic := hm.map _
  have split := IsAlgClosed.splits Q
  apply eq_one_of_monic_natDegree_zero hm
  rw [← hm.natDegree_map (algebraMap ℤ ℂ), split.natDegree_eq_card_roots]
  by_contra h
  have hp : ‖Q.eval 0‖ < 1 := by
    rw [split.eval_eq_prod_roots_of_monic hq]
    apply (product_small _ ?_).2
    · simpa [Multiset.card_eq_zero] using (show Q.roots ≠ 0 from
        fun h0 => h (by rw [h0,Multiset.card_zero]))
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hz
    rw [zero_sub, norm_neg]
    apply hs
    rw [aeval_def, ← eval_map]
    exact (mem_roots hq.ne_zero).mp hx
  have he : Q.eval 0 = ((P.eval 0:ℤ):ℂ) := by
    simp [Q]
  rw [he, Complex.norm_intCast] at hp
  have h' : (1:ℤ) ≤ |P.eval 0| := by have := abs_pos.mpr hz; omega
  exact hp.not_ge (by exact_mod_cast h')

/-- A simple root outside the closed unit disk, with all other roots inside,
determines the full minimal polynomial. -/
theorem pisot_of_root_test {a : ℝ} (ha : 1 < a) (P : ℤ[X]) (hm : P.Monic)
    (hz : P.eval 0 ≠ 0) (hr : aeval (a:ℂ) P = 0)
    (hd : aeval (a:ℂ) (derivative P) ≠ 0)
    (hs : ∀ z : ℂ, aeval z P = 0 → z ≠ (a:ℂ) → ‖z‖ < 1) :
    Pisot a ∧ definingPoly a = P := by
  have hi : IsIntegral ℤ (a:ℂ) := ⟨P,hm,hr⟩
  have hm' := minpoly.monic hi
  obtain ⟨Q,hq⟩ := minpoly.isIntegrallyClosed_dvd hi hr
  have hQ : Q.Monic := hm'.of_mul_monic_left (hq ▸ hm)
  have e : Q = 1 := by
    apply factor_one Q hQ
    · rw [hq,eval_mul] at hz
      exact right_ne_zero_of_mul hz
    intro z hx
    apply hs
    · rw [hq,map_mul,hx,mul_zero]
    intro he
    subst z
    apply hd
    rw [hq,derivative_mul,map_add,map_mul,map_mul,hx,minpoly.aeval,mul_zero,zero_mul,add_zero]
  rw [e,mul_one] at hq
  refine ⟨⟨ha,(isIntegral_algebraMap_iff (B := ℂ)).mp hi,?_⟩,hq.symm⟩
  intro z hc hn
  apply hs z _ hn
  rw [hq, aeval_def, ← eval_map]
  have h := (isConjRoot_iff_mem_minpoly_rootSet (show IsIntegral ℚ (a:ℂ) from hi.tower_top)).mp hc
  have hv := (mem_rootSet'.mp h).2
  rw [aeval_def, ← eval_map, minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi,
    Polynomial.map_map, RingHom.ext_int ((algebraMap ℚ ℂ).comp _) (algebraMap ℤ ℂ)] at hv
  exact hv

theorem Pisot.eval_conjugate {a : ℝ} (ha : Pisot a) {z : ℂ}
    (hz : IsConjRoot ℚ (a:ℂ) z) : aeval z (definingPoly a) = 0 := by
  have hi : IsIntegral ℤ (a:ℂ) := ha.integral.algebraMap
  have h := (isConjRoot_iff_mem_minpoly_rootSet (show IsIntegral ℚ (a:ℂ) from hi.tower_top)).mp hz
  have hv := (mem_rootSet'.mp h).2
  rw [aeval_def, ← eval_map, ha.mapped]
  rw [aeval_def, ← eval_map] at hv
  exact hv

theorem Pisot.degree {a : ℝ} (ha : Pisot a) :
    (definingPoly a).natDegree = (conjugates a).card := by
  rw [← ha.monic.natDegree_map (algebraMap ℤ ℂ),
    (IsAlgClosed.splits _).natDegree_eq_card_roots, ← ha.root_list]
  rfl

theorem Pisot.conj_of_eval {a : ℝ} (ha : Pisot a) {z : ℂ}
    (hz : aeval z (definingPoly a) = 0) : IsConjRoot ℚ (a:ℂ) z := by
  have hi : IsIntegral ℤ (a:ℂ) := ha.integral.algebraMap
  apply isConjRoot_of_aeval_eq_zero hi.tower_top
  rw [aeval_def, ← eval_map, ← ha.mapped, eval_map, ← aeval_def]
  exact hz

/-- A tie between two real conjugates would make -a a conjugate. -/
theorem Pisot.dichotomy {a : ℝ} (ha : Pisot a) (hd : 2 ≤ (definingPoly a).natDegree) :
    DominantPair a ∨ ∃ b : ℝ, DominantReal a b := by
  classical
  let S := (conjugates a).erase (a:ℂ)
  have hs : 0 < S.card := by
    rw [Finset.card_erase_of_mem (ha.mem_conjugates.mpr .refl), ← ha.degree]
    omega
  obtain ⟨z,hz,hm⟩ := S.exists_max_image (fun x => ‖x‖) (Finset.card_pos.mp hs)
  have hz' := ha.mem_conjugates.mp (Finset.mem_erase.mp hz).2
  have bound (y : ℂ) (hy : IsConjRoot ℚ (a:ℂ) y) (hn : y ≠ ↑a) : ‖y‖ ≤ ‖z‖ :=
    hm y (Finset.mem_erase.mpr ⟨hn,ha.mem_conjugates.mpr hy⟩)
  by_cases h : DominantPair a
  · exact Or.inl h
  have real (y : ℂ) (hy : IsConjRoot ℚ (a:ℂ) y) (he : ‖y‖ = ‖z‖) : y = (y.re:ℂ) := by
    refine Complex.ext rfl ?_
    by_contra hne
    exact h ⟨y,hy,hne,fun x hx hn => (bound x hx hn).trans_eq he.symm⟩
  have ez := real z hz' rfl
  right
  refine ⟨z.re,by rwa [← ez],fun e => (Finset.mem_erase.mp hz).1 (ez.trans (congrArg _ e)),?_⟩
  intro y hy hn hnz
  rw [← ez] at hnz ⊢
  refine (bound y hy hn).lt_of_ne (fun he => ?_)
  have ey := real y hy he
  have he' : |y.re| = |z.re| := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      ((congrArg norm ey).symm.trans (he.trans (congrArg norm ez)))
  have ep : y.re ^ 2 = z.re ^ 2 := by rw [← sq_abs, he', sq_abs]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ep with e|e
  · exact hnz (ey.trans ((congrArg Complex.ofReal e).trans ez.symm))
  have en : y = -z := by rw [ey,e,Complex.ofReal_neg,← ez]
  rw [en] at hy
  have ha' : 0 < a := zero_lt_one.trans ha.one_lt
  have ne : -(a:ℂ) ≠ a := by
    rw [← Complex.ofReal_neg]
    exact Complex.ofReal_injective.ne (by linarith)
  have bad := ha.small _ (hy.trans hz'.symm.neg) ne
  rw [norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha'] at bad
  exact ha.one_lt.not_ge bad.le

/-- Reduction of every conjugate to zero forces divisibility of every trace. -/
theorem Pisot.trace_dvd_of_roots {a : ℝ} (ha : Pisot a) (p : ℕ) (hp : p.Prime)
    (h : ∀ J : Ideal (𝓞 ℂ), J.IsMaximal → (p:𝓞 ℂ) ∈ J →
      ∀ x : 𝓞 ℂ, eval x ((definingPoly a).map (Int.castRingHom (𝓞 ℂ))) = 0 → x ∈ J)
    (j : ℕ) : (p:ℤ) ∣ traceAt a j := by
  let I : Ideal ℤ := Ideal.span {(p:ℤ)}
  have hI : I.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp hp).irreducible
  let : CharZero (𝓞 ℂ) := inferInstanceAs (CharZero (integralClosure ℤ ℂ))
  let : Algebra.IsIntegral ℤ (𝓞 ℂ) := ⟨fun x => RingOfIntegers.isIntegral x⟩
  obtain ⟨J,hJ,hov⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 ℂ) I
  have hJp : (p:𝓞 ℂ) ∈ J := by
    have hmem : (p:ℤ) ∈ I := Ideal.mem_span_singleton.mpr (dvd_refl _)
    simpa using (Ideal.mem_of_liesOver J I _).mp hmem
  obtain ⟨s,hp',ht⟩ := ha.powerTrace
  rw [← Ideal.mem_span_singleton]
  change traceAt a j ∈ I
  rw [Ideal.mem_of_liesOver J I, eq_intCast,ht]
  refine Multiset.sum_induction (fun x => x ∈ J) _ (fun _ _ => J.add_mem) J.zero_mem ?_
  intro u hu
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hu
  refine Ideal.pow_mem_of_mem J ?_ _ (by positivity)
  have hr : eval x (rootProduct s) = 0 := by
    rw [rootProduct,eval_multiset_prod, Multiset.map_map]
    exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,hx,by simp⟩)
  exact h J hJ hJp x (hp' ▸ hr)

end PisotFloors
