module

public import Mathlib.NumberTheory.Multiplicity
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.IntervalCases

public section

namespace PisotFloors

private theorem val_bound {q d : ℕ} (hq : 1 < q) (hne : ¬ 3 ∣ q)
    (hres : ¬(q % 9 = 1 ∨ q % 9 = 8)) (hd : 0 < d) :
    padicValNat 3 (q ^ (2*d) - 1) ≤ 1 + padicValNat 3 d := by
  have hq2 : 1 < q ^ 2 := one_lt_pow₀ hq (by decide)
  have h₃ : 3 ∣ q ^ 2 - 1 := by
    have e : q ^ 2 % 3 = 1 := by
      rw [Nat.pow_mod]
      have hh : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hh with h | h <;> rw [h]
    omega
  have h₉ : ¬ 9 ∣ q ^ 2 - 1 := by
    have e : q ^ 2 % 9 ≠ 1 := by
      rw [Nat.pow_mod]
      have hh := Nat.mod_lt q (by decide : 0 < 9)
      interval_cases q % 9 <;> first | decide | omega
    omega
  have hv : padicValNat 3 (q ^ 2 - 1) < 2 := by
    apply lt_of_not_ge
    intro h
    exact h₉ ((padicValNat_dvd_iff_le (by omega : q ^ 2 - 1 ≠ 0)).mpr h)
  have h := padicValNat.pow_sub_pow (by decide : Odd 3) hq2 h₃
    (mt Nat.prime_three.dvd_of_dvd_pow hne) hd.ne'
  rw [one_pow, ← pow_mul] at h
  omega

private theorem period_of_val {m j : ℕ} (hm : 0 < m) (hj : padicValNat 3 m ≤ j) :
    ∃ L : ℕ, 0 < L ∧ ∀ b : ℕ, 3 ^ (j + L*b) ≡ 3 ^ j [MOD m] := by
  let a := 3 ^ padicValNat 3 m
  let n := m / a
  have ha : a ∣ m := pow_padicValNat_dvd
  have hc : Nat.Coprime 3 n := by
    apply Nat.prime_three.coprime_iff_not_dvd.mpr
    intro h
    have he : 3 ^ (padicValNat 3 m + 1) ∣ m := by
      rw [pow_succ]
      exact (Nat.dvd_div_iff_mul_dvd ha).mp h
    exact (Nat.lt_succ_self _).not_ge ((padicValNat_dvd_iff_le hm.ne').mp he)
  have he : a * n = m := Nat.mul_div_cancel' ha
  refine ⟨n.totient, Nat.totient_pos.mpr (Nat.pos_of_ne_zero (fun h => ?_)), fun b => ?_⟩
  · rw [h, mul_zero] at he
    omega
  · have e := ((Nat.ModEq.pow_totient hc).pow b).mul_left' (3 ^ j)
    rw [one_pow, mul_one, ← pow_mul, ← pow_add] at e
    exact e.of_dvd (he ▸ (show a*n ∣ 3^j*n from Nat.mul_dvd_mul_right (pow_dvd_pow 3 hj) n))

theorem common_return {q d j : ℕ} (hq : q.Prime) (hbig : 3 < q)
    (hres : ¬(q % 9 = 1 ∨ q % 9 = 8)) (hd : 0 < d) (hj : 1 + padicValNat 3 d ≤ j)
    (B : ℕ) :
    ∃ k ≥ B, 3 ^ k ≡ 3 ^ j [MOD 2 ^ (2*d) - 1] ∧ 3 ^ k ≡ 3 ^ j [MOD q ^ (2*d) - 1] := by
  have hn : ¬ 3 ∣ q := fun h => by rcases (Nat.dvd_prime hq).mp h with h | h <;> omega
  obtain ⟨L,hl,el⟩ := period_of_val (Nat.sub_pos_of_lt
    (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : 2*d ≠ 0)))
    ((val_bound (by decide) (by decide) (by decide) hd).trans hj)
  obtain ⟨M,hm,em⟩ := period_of_val (Nat.sub_pos_of_lt
    (one_lt_pow₀ hq.one_lt (by omega : 2*d ≠ 0)))
    ((val_bound hq.one_lt hn hres hd).trans hj)
  refine ⟨j+L*(M*B), ?_, el _, ?_⟩
  · exact (Nat.le_mul_of_pos_left B hm).trans ((Nat.le_mul_of_pos_left _ hl).trans
      (Nat.le_add_left _ _))
  · rw [mul_left_comm]
    exact em _

end PisotFloors
