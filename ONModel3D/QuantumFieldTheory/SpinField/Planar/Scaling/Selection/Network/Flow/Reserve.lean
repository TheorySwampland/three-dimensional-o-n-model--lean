module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A fixed reserve per mark suffices after rescaling the gap integral.
Every exponent strictly larger than three pays this reserve at large ratios. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow

open Filter

variable {B δ g g₁ g₂ t : ℝ}

/-- Weight per mark before a change of width. -/
def markPrice (B : ℝ) : ℝ := (B⁻¹)^3 * Real.exp (-5)

theorem markPrice_pos (hB : 0 < B) : 0 < markPrice B :=
  mul_pos (pow_pos (inv_pos.mpr hB) _) (Real.exp_pos _)

theorem markPrice_twenty (h : 4 * Real.exp 1 ≤ B) (n : ℕ) :
    (B⁻¹)^(20*n) ≤ markPrice B^n := by
  have he : Real.exp 1 ≤ B :=
    (le_mul_of_one_le_left (Real.exp_pos _).le (by norm_num : (1:ℝ) ≤ 4)).trans h
  have hB := (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)).trans he
  have hp := zero_lt_one.trans_le hB
  have hm : Real.exp 5 ≤ B^17 := by
    have hc := (pow_le_pow_left₀ (Real.exp_pos _).le he 5).trans
      (pow_le_pow_right₀ hB (show 5 ≤ (17:ℕ) by decide))
    simpa only [Real.exp_one_pow,Nat.cast_ofNat] using hc
  rw [pow_mul]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [show 20 = (3:ℕ) + 17 by decide,pow_add,markPrice,Real.exp_neg,inv_pow B 17]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hm) (by positivity)

/-- Absorb the cubic factor of an arm and the cost of its extra gap. -/
theorem markPrice_pay (hB : 0 < B) (n : ℕ) :
    (4 * B^3)^n * (markPrice B^n * Real.exp (n * 2)) ≤ 1 := by
  rw [Real.exp_natCast_mul,← mul_pow,← mul_pow]
  refine pow_le_one₀ (mul_nonneg (by positivity)
    (mul_nonneg (markPrice_pos hB).le (Real.exp_pos _).le)) ?_
  have he : (4:ℝ) ≤ Real.exp 3 := by linarith only [Real.add_one_le_exp 3]
  rw [markPrice,mul_assoc ((B⁻¹)^3),← Real.exp_add,show (-5:ℝ)+2 = -3 by norm_num,
    Real.exp_neg,inv_pow]
  field_simp
  exact he

theorem markPrice_decay (hδ : 0 < δ) :
    ∀ᶠ B : ℕ in atTop, (B:ℝ)^(-(3+4*δ)) ≤ markPrice B := by
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop 0,
    (ht.atTop_mul_const (by positivity : 0 < 4*δ)).eventually_ge_atTop 5] with B hB h
  have hp : (0:ℝ) < B := Nat.cast_pos.mpr hB
  rw [Real.rpow_neg hp.le,Real.rpow_add hp,Real.rpow_ofNat,mul_inv,markPrice,inv_pow,
    Real.rpow_def_of_pos hp,Real.exp_neg]
  exact mul_le_mul_of_nonneg_left
    (inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr h)) (by positivity)

/-- The gap width per unit of graph width. -/
def gapRate (B : ℝ) : ℝ := (1 + max 0 (5 * Real.log B))⁻¹

theorem gapRate_pos (B : ℝ) : 0 < gapRate B :=
  inv_pos.mpr (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _))

theorem gapRate_le_one (B : ℝ) : gapRate B ≤ 1 :=
  inv_le_one_of_one_le₀ (le_add_of_nonneg_right (le_max_left _ _))

theorem gapRate_pay (B : ℝ) : gapRate B * (5 * Real.log B) ≤ 1 := by
  rw [gapRate,inv_mul_le_iff₀ (add_pos_of_pos_of_nonneg one_pos (le_max_left _ _)),mul_one]
  exact (le_max_right _ _).trans (le_add_of_nonneg_left zero_le_one)

theorem gapRate_add (B : ℝ) (ht : 0 ≤ t) (h : g ≤ g₁ + t) :
    gapRate B * g ≤ gapRate B * g₁ + t := by
  refine (mul_le_mul_of_nonneg_left h (gapRate_pos B).le).trans ?_
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left ht (gapRate_le_one B))

theorem gapRate_split (B : ℝ) (ht : 0 ≤ t) (h : g₁ + g₂ ≤ g + t) :
    gapRate B * g₁ + gapRate B * g₂ ≤ gapRate B * g + t := by
  rw [← mul_add]
  exact gapRate_add B ht h

theorem gapRate_span (B : ℝ) (n : ℕ) (ht : 0 ≤ t)
    (h : g ≤ t + n * (5 * Real.log B)) : gapRate B * g ≤ t + n := by
  refine (mul_le_mul_of_nonneg_left h (gapRate_pos B).le).trans ?_
  rw [mul_add,mul_left_comm (gapRate B)]
  exact add_le_add (mul_le_of_le_one_left ht (gapRate_le_one B))
    (mul_le_of_le_one_right (Nat.cast_nonneg n) (gapRate_pay B))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow
end
