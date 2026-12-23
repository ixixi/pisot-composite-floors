module

public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.NumberTheory.RamificationInertia.Galois

open NumberField

public section

namespace PisotFloors

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

/-- A single residue field suffices, including at ramified primes. -/
theorem reduce_sum {ι : Type*} (S : Finset ι) (x : ι → 𝓞 K)
    {m n q : ℕ} (hq : q.Prime) (hm : 0 < m) (hn : 0 < n)
    (he : m ≡ n [MOD q ^ (2 * Nat.card Gal(K/ℚ)) - 1])
    {a b : ℤ} (ha : (a : 𝓞 K) = ∑ i ∈ S, x i ^ m)
    (hb : (b : 𝓞 K) = ∑ i ∈ S, x i ^ n) : (q : ℤ) ∣ a - b := by
  classical
  let p : Ideal ℤ := Ideal.span {(q:ℤ)}
  have hp : p.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible
    (Nat.prime_iff_prime_int.mp hq).irreducible
  obtain ⟨P, hP, hover⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 K) p
  let : MulSemiringAction Gal(K/ℚ) (𝓞 K) :=
    IsIntegralClosure.MulSemiringAction ℤ ℚ K (𝓞 K)
  have := IsGaloisGroup.of_isFractionRing Gal(K/ℚ) ℤ (𝓞 K) ℚ K
  have hd : P.inertiaDeg ℤ ∣ 2 * Nat.card Gal(K/ℚ) := by
    rw [← Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn p (𝓞 K) Gal(K/ℚ),
      Ideal.inertiaDegIn_eq_inertiaDeg p P Gal(K/ℚ)]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_left _ _) _) _
  have hc : Nat.card (𝓞 K ⧸ P) = q ^ P.inertiaDeg ℤ := by
    simpa only [Int.natAbs_natCast, Ideal.absNorm_apply, Submodule.cardQuot_apply] using
      (Ideal.natAbs_pow_inertiaDeg (q:ℤ) P).symm
  let := Ideal.Quotient.field P
  have : Finite (𝓞 K ⧸ P) := Nat.finite_of_card_ne_zero (by rw [hc]; exact pow_ne_zero _ hq.ne_zero)
  let := Fintype.ofFinite (𝓞 K ⧸ P)
  rw [Nat.card_eq_fintype_card] at hc
  have e (y : 𝓞 K ⧸ P) : y ^ m = y ^ n := by
    by_cases hy : y = 0
    · rw [hy, zero_pow hm.ne', zero_pow hn.ne']
    apply pow_eq_pow_of_modEq _ (FiniteField.pow_card_sub_one_eq_one y hy)
    rw [hc]
    exact he.of_dvd (Nat.pow_sub_one_dvd_pow_sub_one q hd)
  rw [← Ideal.mem_span_singleton]
  change a - b ∈ p
  rw [Ideal.mem_of_liesOver P p, map_sub, eq_intCast, eq_intCast, ← Ideal.Quotient.eq, ha, hb]
  simp only [map_sum, map_pow, e]

end PisotFloors
