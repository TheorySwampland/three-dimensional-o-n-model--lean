module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Definition
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Current.Record
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A decreasing sequence which loses at most the factor `c / M` from its records to
their multiples has records at bounded logarithmic distance, and if every late
radius is a record it decreases with every exponent above one. This is the
bootstrap of plateau/drift.md. Each step returns to records of constant one, so the
constants are not circular. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain

open Current (Record)

variable {b : ℕ → ℝ} {ρ c C : ℝ}

/-- Peaks follow each other at distance at most `k`. -/
theorem exists_late {k m₀ : ℕ} (hm : Record b ρ m₀)
    (hk : ∀ m ≥ m₀, Record b ρ m → (2:ℝ) ^ (ρ * m) * b (2 ^ m) <
      2 ^ (ρ * (m + k : ℕ)) * b (2 ^ (m + k))) {n : ℕ} (hn : m₀ ≤ n) :
    ∃ m, m₀ ≤ m ∧ m ≤ n ∧ n < m + k ∧ Record b ρ m := by
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | h
    · exact absurd (hk m₀ le_rfl hm) (by simp)
    · exact h
  induction n, hn using Nat.le_induction with
  | base => exact ⟨m₀,le_rfl,le_rfl,by omega,hm⟩
  | succ n hn ih =>
    obtain ⟨m,h1,h2,h3,h4⟩ := ih
    by_cases h5 : n + 1 < m + k
    · exact ⟨m,h1,by omega,h5,h4⟩
    have h6 : n + 1 = m + k := by omega
    obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image (Finset.range (m + k + 1))
      (fun l : ℕ => (2:ℝ) ^ (ρ * l) * b (2 ^ l)) ⟨0,by simp⟩
    have hp' : p ≤ m + k := by simpa [Nat.lt_succ_iff] using hp
    have h7 : m < p := by
      by_contra h
      have h8 := h4 p (not_lt.mp h)
      have h9 := hmax (m + k) (by simp)
      exact absurd (hk m h1 h4) (not_lt.mpr (h9.trans h8))
    exact ⟨p,by omega,by omega,by omega,fun l hl => hmax l (by simp; omega)⟩

/-- Every late radius is a record if the peaks are dense. -/
theorem record_of_late (hb : ∀ n, 0 < b n) (ha : Antitone b) (hρ : 0 ≤ ρ) (hc : 0 < c)
    {k m₀ : ℕ} (hr : ∀ m ≥ m₀, Record b ρ m → IsRecord b ρ C (2 ^ m))
    (hl : ∀ m ≥ m₀, Record b ρ m → c * b (2 ^ m) ≤ b (2 ^ (m + k)))
    (hp : ∀ n ≥ m₀, ∃ m, m₀ ≤ m ∧ m ≤ n ∧ n < m + k ∧ Record b ρ m) :
    ∀ R : ℕ, 2 ^ m₀ ≤ R → IsRecord b ρ (max C 1 * 2 ^ ρ / c) R := by
  intro R hR l hl1 hlR
  have hR0 : 0 < R := (Nat.two_pow_pos _).trans_le hR
  have hn : m₀ ≤ Nat.log 2 R + 1 := by
    have := Nat.le_log_of_pow_le one_lt_two hR
    omega
  obtain ⟨m,h1,h2,h3,h4⟩ := hp _ hn
  have hR' : (0:ℝ) < R := by exact_mod_cast hR0
  have hl' : (0:ℝ) < l := by exact_mod_cast hl1
  have h5 : c * b (2 ^ m) ≤ b R := (hl m h1 h4).trans
    (ha ((Nat.lt_pow_succ_log_self one_lt_two R).le.trans (Nat.pow_le_pow_right two_pos (by omega))))
  have h6 : ((2 ^ m : ℕ) : ℝ) ≤ 2 * R := by
    have h7 : 2 ^ m ≤ 2 * R := calc
      2 ^ m ≤ 2 ^ (Nat.log 2 R + 1) := Nat.pow_le_pow_right two_pos h2
      _ = 2 * 2 ^ Nat.log 2 R := by ring
      _ ≤ 2 * R := Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hR0.ne')
    exact_mod_cast h7
  have h8 : 1 ≤ ((R:ℝ) / l) ^ ρ := Real.one_le_rpow
    ((one_le_div hl').mpr (by exact_mod_cast hlR)) hρ
  have h9 : b l ≤ max C 1 * 2 ^ ρ * (R / l) ^ ρ * b (2 ^ m) := by
    have h2ρ : (1:ℝ) ≤ 2 ^ ρ := Real.one_le_rpow one_le_two hρ
    have hbm := (hb (2 ^ m)).le
    rcases le_total l (2 ^ m) with h | h
    · refine (hr m h1 h4 l hl1 h).trans (mul_le_mul_of_nonneg_right ?_ hbm)
      rw [mul_assoc,← Real.mul_rpow (by norm_num) (by positivity)]
      refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow (by positivity) ?_ hρ)
        (by positivity) (by positivity)
      rw [← mul_div_assoc]
      gcongr
    · refine (ha h).trans (le_mul_of_one_le_left hbm ?_)
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (le_max_right _ _) h2ρ) h8
  calc b l ≤ max C 1 * 2 ^ ρ * (R / l) ^ ρ * b (2 ^ m) := h9
    _ ≤ max C 1 * 2 ^ ρ * (R / l) ^ ρ * (b R / c) := by
        gcongr
        rw [le_div_iff₀ hc,mul_comm]
        exact h5
    _ = _ := by ring

/-- One step with exponent `ρ` at every late radius gives the exponent for all radii. -/
theorem record_of_step (hb : ∀ n, 0 < b n) (ha : Antitone b) (hρ : 0 ≤ ρ) {M R₁ : ℕ} (hM : 2 ≤ M)
    (hs : ∀ R ≥ R₁, b R ≤ (M:ℝ) ^ ρ * b (M * R)) :
    ∀ R ≥ R₁, IsRecord b ρ ((M:ℝ) ^ ρ * (b 0 / b R₁)) R := by
  have hM0 : (0:ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have ht (t : ℕ) (R : ℕ) (h : R₁ ≤ R) : b R ≤ ((M:ℝ) ^ ρ) ^ t * b (M ^ t * R) := by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := hs (M ^ t * R) (h.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      calc b R ≤ ((M:ℝ) ^ ρ) ^ t * b (M ^ t * R) := ih
        _ ≤ ((M:ℝ) ^ ρ) ^ t * ((M:ℝ) ^ ρ * b (M * (M ^ t * R))) := by gcongr
        _ = _ := by rw [pow_succ,pow_succ,mul_assoc,mul_comm (M ^ t) M,mul_assoc]
  intro R hR' l hl hlR
  have hl0 : (0:ℝ) < l := by exact_mod_cast hl
  have hq : 1 ≤ b 0 / b R₁ := (one_le_div (hb _)).mpr (ha (Nat.zero_le _))
  let l' := max l R₁
  have hl' : l' ≤ R := max_le hlR hR'
  have hl0' : 0 < l' := (Nat.lt_of_lt_of_le Nat.zero_lt_one hl).trans_le (le_max_left _ _)
  let t := Nat.log M (R / l')
  have h1 : M ^ t * l' ≤ R := (Nat.mul_le_mul_right _ (Nat.pow_log_le_self M
    (Nat.div_pos hl' hl0').ne')).trans (Nat.div_mul_le_self _ _)
  have h2 : R ≤ M ^ (t + 1) * l' := by
    have := Nat.lt_pow_succ_log_self (by omega : 1 < M) (R / l')
    exact ((Nat.div_lt_iff_lt_mul hl0').mp this).le
  have h3 : b l' ≤ (M:ℝ) ^ ρ * (R / l) ^ ρ * b R := by
    have h4 := (ht (t + 1) l' (le_max_right _ _)).trans
      (mul_le_mul_of_nonneg_left (ha h2) (by positivity))
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ (hb R).le)
    rw [pow_succ',← Real.rpow_natCast,← Real.rpow_mul hM0.le,mul_comm ρ,Real.rpow_mul hM0.le,
      Real.rpow_natCast]
    refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ?_ hρ) (by positivity)
    rw [le_div_iff₀ hl0]
    calc (M:ℝ) ^ t * l ≤ (M:ℝ) ^ t * l' := by
          gcongr
          exact_mod_cast le_max_left l R₁
      _ ≤ R := by exact_mod_cast h1
  have h5 : b l ≤ b 0 / b R₁ * b l' := by
    rcases le_total R₁ l with h | h
    · rw [show l' = l from max_eq_left h]
      exact le_mul_of_one_le_left (hb l).le hq
    · rw [show l' = R₁ from max_eq_right h,div_mul_cancel₀ _ (hb _).ne']
      exact ha (Nat.zero_le _)
  calc b l ≤ b 0 / b R₁ * b l' := h5
    _ ≤ b 0 / b R₁ * ((M:ℝ) ^ ρ * (R / l) ^ ρ * b R) := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain
end
