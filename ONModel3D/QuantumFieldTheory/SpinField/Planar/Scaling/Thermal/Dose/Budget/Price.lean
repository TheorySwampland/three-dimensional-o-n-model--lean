module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A summable doubling budget. At stage i the price is
B/(i+1)². A contribution k stages old may cost (k+1)³ times
the current price, so recentering can always pay for a fresh error.
The allowance grows slower than every strictly positive power of
the ratio of radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget

open Filter

variable {B D : ℝ} {i k : ℕ}

def weight (k : ℕ) : ℝ := ((k:ℝ)+1)^3

def price (B : ℝ) (i : ℕ) : ℝ := B / ((i:ℝ)+1)^2

theorem weight_one (k : ℕ) : 1 ≤ weight k :=
  one_le_pow₀ (by exact le_add_of_nonneg_left (Nat.cast_nonneg _))

theorem weight_mono : Monotone weight :=
  fun _ _ h => pow_le_pow_left₀ (by positivity) (add_le_add_left (Nat.cast_le.mpr h) 1) 3

theorem price_nonneg (h : 0 ≤ B) (i : ℕ) : 0 ≤ price B i := by
  unfold price
  positivity

theorem price_le (h : 0 ≤ B) (i : ℕ) : price B i ≤ B :=
  div_le_self h (one_le_pow₀ (by exact le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem fresh (h : 0 ≤ B) (hd : D ≤ 1/4) (i : ℕ) : D * price B i ≤ price B (i+1) := by
  refine (mul_le_mul_of_nonneg_right hd (price_nonneg h i)).trans ?_
  rw [price,price,Nat.cast_add_one,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hp := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (i:ℝ)+1+1)
    (by linarith only [Nat.cast_nonneg (α := ℝ) i] : (i:ℝ)+1+1 ≤ 2*(i+1)) 2
  linarith only [mul_le_mul_of_nonneg_left hp h]

theorem earlier (h : 0 ≤ B) (hd : D ≤ 1) (hk : k ≤ i) :
    (weight k + D) * price B i ≤ weight (k+1) * price B (i+1) := by
  have h₁ : D ≤ ((k:ℝ)+1)^2 :=
    hd.trans (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _)))
  have h₂ : ((k:ℝ)+1)*(i+1+1) ≤ ((k:ℝ)+1+1)*(i+1) := by
    linarith only [(Nat.cast_le.mpr hk : (k:ℝ) ≤ i)]
  rw [price,price,weight,weight,Nat.cast_add_one,Nat.cast_add_one,← mul_div_assoc,
    ← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add_right h₁ _) h) (sq_nonneg _)).trans ?_
  calc
    _ = (((k:ℝ)+1)*(i+1+1))^2 * (((k:ℝ)+1+1)*B) := by ring
    _ ≤ (((k:ℝ)+1+1)*(i+1))^2 * (((k:ℝ)+1+1)*B) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₂ _) (by positivity)
    _ = _ := by ring

theorem telescope (h : 0 ≤ D) (hb : 0 ≤ B) (i : ℕ) :
    D * price B i + 2 * D * B / ((i:ℝ)+1+1) ≤ 2 * D * B / ((i:ℝ)+1) := by
  rw [price]
  field_simp
  linarith only [mul_nonneg (mul_nonneg h hb) (Nat.cast_nonneg (α := ℝ) i)]

theorem weight_power {q : ℝ} (hq : 1 < q) :
    ∃ C > (0:ℝ), ∀ k : ℕ, weight k ≤ C * q^k := by
  have hp := zero_lt_one.trans hq
  obtain ⟨A,hA⟩ := (tendsto_pow_const_div_const_pow_of_one_lt 3 hq).bddAbove_range
  refine ⟨max 1 A * q,by positivity,fun k => ?_⟩
  have hh : ((k+1:ℕ):ℝ)^3 / q^(k+1) ≤ max 1 A :=
    (hA (Set.mem_range_self (k+1))).trans (le_max_right ..)
  rw [div_le_iff₀ (by positivity),Nat.cast_add_one,pow_succ' q k,← mul_assoc] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Budget
end
