module

public import PisotFloors.Orbit
public import Mathlib.Data.Nat.Factorization.Induction

open Filter

@[expose] public section
namespace PisotFloors

/-- The indices are in arithmetic progression. Only the tail must be composite. -/
def CompositeProgression (a : ℝ) : Prop :=
  ∃ j L : ℕ, 0 < j ∧ 0 < L ∧ ∀ᶠ b : ℕ in atTop,
    1 < floorAt a (j+L*b) ∧ ¬ (floorAt a (j+L*b)).Prime

def parityChoice (n : ℤ) : ℤ := 1 - n % 2

noncomputable def correction (a : ℝ) (j : ℕ) : ℤ :=
  if a ^ (3^j : ℕ) < (traceAt a j : ℝ) then 1 else 0

variable {a : ℝ}

theorem parityChoice_cases (t : ℤ) : parityChoice t = 0 ∨ parityChoice t = 1 := by
  unfold parityChoice
  omega

theorem correction_cases (a : ℝ) (j : ℕ) : correction a j = 0 ∨ correction a j = 1 := by
  unfold correction
  split <;> simp

theorem Pisot.floor_eq (ha : Pisot a) :
    ∀ᶠ j in atTop, (floorAt a j : ℤ) = traceAt a j - correction a j := by
  have h : 0 < a := zero_lt_one.trans ha.one_lt
  filter_upwards [ha.orbit_data.close] with j hj
  exact trace_floor (by positivity) hj

theorem Pisot.odd_choice (ha : Pisot a) :
    ∀ᶠ j in atTop, (floorAt a j).Prime → correction a j = parityChoice (traceAt a j) := by
  filter_upwards [ha.floor_eq, floor_large ha.one_lt 2] with j hj hlarge hp
  change 2 < floorAt a j at hlarge
  obtain ⟨k,hk⟩ := hp.odd_of_ne_two (by omega)
  have h := correction_cases a j
  unfold parityChoice
  omega

theorem tail_progression (j L : ℕ) (hl : 0 < L) :
    Tendsto (fun b : ℕ => j + L*b) atTop atTop := by
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  exact fun b => (Nat.le_mul_of_pos_left b hl).trans (Nat.le_add_left _ _)

theorem eventually_prime_no_progression
    (hp : ∀ᶠ j in atTop, (floorAt a j).Prime) : ¬ CompositeProgression a := by
  rintro ⟨j,L,_,hl,h⟩
  obtain ⟨_,hc,he⟩ := (h.and ((tail_progression j L hl).eventually hp)).exists
  exact hc.2 he

/-- Simultaneous trace returns for every prime, including three. -/
theorem return_progression {t : ℕ → ℤ} {d q j : ℕ} (hd : 0 < d) (hq : q.Prime)
    (ret : ∀ (p : ℕ), p.Prime → ∀ i k : ℕ,
      3^k ≡ 3^i [MOD p ^ (2*d) - 1] → (p:ℤ) ∣ t k - t i)
    (h₂ : padicValNat 3 (2^(2*d)-1) ≤ j) (hv : padicValNat 3 (q^(2*d)-1) ≤ j) :
    ∃ L : ℕ, 0 < L ∧ ∀ b : ℕ, (2:ℤ) ∣ t (j+L*b) - t j ∧
      (q:ℤ) ∣ t (j+L*b) - t j := by
  obtain ⟨L,hL,eL⟩ := period_of_val (Nat.sub_pos_of_lt
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : 2*d ≠ 0))) h₂
  obtain ⟨M,hM,eM⟩ := period_of_val (Nat.sub_pos_of_lt
    (one_lt_pow₀ hq.one_lt (by omega : 2*d ≠ 0))) hv
  refine ⟨L*M, Nat.mul_pos hL hM, fun b => ?_⟩
  rw [mul_assoc]
  exact ⟨ret _ Nat.prime_two _ _ (eL _), ret q hq _ _ (by rw [mul_left_comm]; exact eM _)⟩

/-- A divisor of the odd candidate can certify a progression even before
the two-way floor formula starts to hold. -/
theorem Pisot.progression_of_return (ha : Pisot a) {q j : ℕ}
    (hj : 0 < j) (hq : q.Prime) (hdiv : (q:ℤ) ∣ traceAt a j - parityChoice (traceAt a j))
    (ret : ∃ L : ℕ, 0 < L ∧ ∀ b : ℕ, (2:ℤ) ∣ traceAt a (j+L*b) - traceAt a j ∧
      (q:ℤ) ∣ traceAt a (j+L*b) - traceAt a j) : CompositeProgression a := by
  obtain ⟨L,hL,h⟩ := ret
  have ht := tail_progression j L hL
  refine ⟨j,L,hj,hL,?_⟩
  filter_upwards [ht.eventually ha.floor_eq, ht.eventually ha.odd_choice,
    ht.eventually (floor_large ha.one_lt q)] with b he hc hb
  change q < floorAt a (j+L*b) at hb
  refine ⟨hq.one_lt.trans hb, fun hp => ?_⟩
  have h₂ := (h b).1
  have eq : parityChoice (traceAt a (j+L*b)) = parityChoice (traceAt a j) := by
    unfold parityChoice
    omega
  have d : (q:ℤ) ∣ (floorAt a (j+L*b) : ℤ) := by
    rw [he, hc hp, eq, ← sub_add_sub_cancel (traceAt a (j+L*b)) (traceAt a j)]
    exact dvd_add (h b).2 hdiv
  have dd : q ∣ floorAt a (j+L*b) := by exact_mod_cast d
  exact hb.ne ((Nat.dvd_prime hp).mp dd |>.resolve_left hq.ne_one)

private theorem prime_bound {q d j m : ℕ} (hq : q.Prime) (hd : 0 < d)
    (hj : m + padicValNat 3 d ≤ j) (hv : j < padicValNat 3 (q^(2*d)-1)) :
    (3:ℤ)^m ∣ (q:ℤ)^2-1 := by
  have hq2 := one_lt_pow₀ hq.one_lt (by decide : 2 ≠ 0)
  have hn : ¬ 3 ∣ q := by
    intro h
    have he := ((Nat.dvd_prime hq).mp h).resolve_left (by decide)
    subst q
    have e : 3^(2*d) % 3 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self _ (by omega))
    have g : 3 ∣ 3^(2*d)-1 := by
      have hh : 1 < 3^(2*d) := one_lt_pow₀ (by decide) (by omega)
      simpa using (padicValNat_dvd_iff_le (by omega : 3^(2*d)-1 ≠ 0)).mpr
        (by omega : 1 ≤ padicValNat 3 (3^(2*d)-1))
    have hh : 1 < 3^(2*d) := one_lt_pow₀ (by decide) (by omega)
    omega
  have h₃ : 3 ∣ q^2 - 1 := by
    have e : q^2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have hh : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hh with h | h <;> rw [h]
    omega
  have h := padicValNat.pow_sub_pow (by decide : Odd 3) hq2 h₃
    (mt Nat.prime_three.dvd_of_dvd_pow hn) hd.ne'
  rw [one_pow, ← pow_mul] at h
  have dd : 3^m ∣ q^2-1 :=
    (padicValNat_dvd_iff_le (by omega : q^2-1 ≠ 0)).mpr (by omega)
  have e := Int.natCast_dvd_natCast.mpr dd
  rw [Int.natCast_sub hq2.le] at e
  exact_mod_cast e

private theorem signed_product {n m : ℕ} (hn : n ≠ 0)
    (h : ∀ q : ℕ, q.Prime → q ∣ n → (3:ℤ)^m ∣ (q:ℤ)^2 - 1) :
    (3:ℤ)^m ∣ (n:ℤ)-1 ∨ (3:ℤ)^m ∣ (n:ℤ)+1 := by
  have sq : (3:ℤ)^m ∣ (n:ℤ)^2-1 := by
    induction n using induction_on_primes with
    | zero => contradiction
    | one => simp
    | prime_mul p r hp ih =>
      have hd := ih (by intro e; simp [e] at hn)
        (fun q hq he => h q hq (dvd_mul_of_dvd_right he p))
      have f := h p hp (dvd_mul_right _ _)
      rw [Nat.cast_mul, show ((p:ℤ)*r)^2-1 = ((p:ℤ)^2-1)*r^2+((r:ℤ)^2-1) by ring]
      exact dvd_add (dvd_mul_of_dvd_left f _) hd
  rw [show (n:ℤ)^2-1 = ((n:ℤ)-1)*(n+1) by ring] at sq
  have hp : Prime (3:ℤ) := Nat.prime_iff_prime_int.mp Nat.prime_three
  by_cases h₀ : (3:ℤ) ∣ (n:ℤ)-1
  · exact Or.inl (hp.pow_dvd_of_dvd_mul_right m (by omega) sq)
  exact Or.inr (hp.pow_dvd_of_dvd_mul_left m h₀ sq)

theorem Pisot.no_progression_mod (ha : Pisot a) (hn : ¬ CompositeProgression a) (m : ℕ) :
    ∀ᶠ j in atTop, ∃ e : ℤ, (e = -1 ∨ e = 1) ∧
      (3:ℤ)^m ∣ traceAt a j - (parityChoice (traceAt a j) + e) := by
  obtain ⟨d,hd,ret⟩ := ha.orbit_data.returns
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (m + padicValNat 3 d),
    eventually_ge_atTop (padicValNat 3 (2^(2*d)-1)), ha.floor_eq, floor_large ha.one_lt 2]
    with j hj hm h₂ he hb
  let b := traceAt a j - parityChoice (traceAt a j)
  have pos : 0 < b := by
    change 2 < floorAt a j at hb
    have := correction_cases a j
    have := parityChoice_cases (traceAt a j)
    unfold b
    omega
  have eq := Int.toNat_of_nonneg pos.le
  have h (q : ℕ) (hq : q.Prime) (hdiv : q ∣ b.toNat) : (3:ℤ)^m ∣ (q:ℤ)^2-1 := by
    refine prime_bound hq hd hm (lt_of_not_ge fun hv => hn ?_)
    apply ha.progression_of_return hj hq _ (return_progression hd hq ret h₂ hv)
    change (q:ℤ) ∣ b
    rw [← eq]
    exact_mod_cast hdiv
  have hs := signed_product (n := b.toNat) (by omega) h
  rw [eq] at hs
  rcases hs with h|h
  · exact ⟨1,Or.inr rfl,by rw [← sub_sub]; exact h⟩
  exact ⟨-1,Or.inl rfl,by rw [← sub_sub, sub_neg_eq_add]; exact h⟩

end PisotFloors
