module

public import PisotFloors.Reduction
public import PisotFloors.TraceModNine
public import PisotFloors.Period

open NumberField

public section
namespace PisotFloors

/-- Two properties of an integer trace sequence, independent of the real embedding. -/
structure TraceLaws (t : ℕ → ℤ) : Prop where
  stable : ∀ j ≥ 1, 9 ∣ t j - t 1
  repeatable : ∃ J, ∀ j ≥ J, ∀ q : ℕ, q.Prime → 3 < q →
    ¬(q % 9 = 1 ∨ q % 9 = 8) →
    ∀ B : ℕ, ∃ k ≥ B, 2 ∣ t k - t j ∧ (q:ℤ) ∣ t k - t j

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]

theorem trace_laws {ι : Type*} (S : Finset ι) (x : ι → 𝓞 K) (t : ℕ → ℤ)
    (ht : ∀ j, (t j : 𝓞 K) = ∑ i ∈ S, x i ^ (3 ^ j : ℕ)) : TraceLaws t := by
  constructor
  · intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ j hj ih =>
      obtain _ | j := j
      · omega
      have h : 9 ∣ t (j+1+1) - t (j+1) := by
        refine trace_nine S (fun i => x i ^ (3 ^ j : ℕ)) (ht j) ?_ ?_
        · simp only [ht, pow_succ (3:ℕ) j, pow_mul]
        · simp only [ht, ← pow_mul, pow_add (3:ℕ) j 2]
          rfl
      omega
  · refine ⟨1 + padicValNat 3 (Nat.card Gal(K/ℚ)), ?_⟩
    intro j hj q hq hbig hres B
    obtain ⟨k,hk,h₂,hp⟩ := common_return hq hbig hres Nat.card_pos hj B
    exact ⟨k,hk,reduce_sum S x Nat.prime_two (by positivity) (by positivity) h₂ (ht k) (ht j),
      reduce_sum S x hq (by positivity) (by positivity) hp (ht k) (ht j)⟩

theorem orbit_trace (S : Finset K)
    (hi : ∀ x ∈ S, IsIntegral ℤ x)
    (he : ∀ σ : Gal(K/ℚ), ∀ x : K, x ∈ S ↔ σ x ∈ S) :
    (∃ z : ℤ, (z:K) = ∏ x ∈ S, x) ∧
    ∃ t : ℕ → ℤ, (∀ j, (t j : K) = ∑ x ∈ S, x ^ (3 ^ j : ℕ)) ∧ TraceLaws t := by
  classical
  constructor
  · apply fixed_integer (IsIntegral.prod _ hi)
    intro σ
    rw [map_prod]
    exact Finset.prod_equiv σ.toEquiv (he σ) fun _ _ => rfl
  have h (j : ℕ) : ∃ z : ℤ, (z:K) = ∑ x ∈ S, x ^ (3 ^ j : ℕ) := by
    apply fixed_integer (IsIntegral.sum _ (fun x hx => (hi x hx).pow _))
    intro σ
    simp only [map_sum, map_pow]
    exact Finset.sum_equiv σ.toEquiv (he σ) fun _ _ => rfl
  choose t ht using h
  let X : K → 𝓞 K := fun x => if hx : x ∈ S then ⟨x,hi x hx⟩ else 0
  refine ⟨t,ht,trace_laws S X t ?_⟩
  intro j
  apply RingOfIntegers.ext
  simp only [map_sum, map_intCast, ht, map_pow]
  exact Finset.sum_congr rfl fun x hx => by simp [X,hx]; rfl

end PisotFloors
