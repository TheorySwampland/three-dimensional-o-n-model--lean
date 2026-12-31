module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Wing.Collar.Total
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! When the microscopic width lies between the fourth and third
powers of the truncation length, the endpoint bill is at most a
constant times the same logarithmic weight as the terminal sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar

open Real Set Biarc
open Strong.Hinge (Average Paid Priced)

structure Width (l b δ : ℝ) : Prop where
  unit : l ∈ Ioc (0:ℝ) (1/10^20)
  small : 10^20*l ≤ δ
  range : b ∈ Icc (l^4) (l^3)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {X : H}
    {l b δ C l₀ r : ℝ}

theorem weight_dilate (hl : 0 < l) : weight (1000*l) ≤ 1000*weight l := by
  rw [weight_formula (by positivity),weight_formula hl,log_mul (by norm_num) hl.ne']
  linarith only [mul_nonneg hl.le (log_nonneg (by norm_num : (1:ℝ) ≤ 1000))]

theorem length_weight (hl : l ∈ Ioc (0:ℝ) 1) : l ≤ weight l := by
  rw [weight_formula hl.1]
  linarith only [mul_nonpos_of_nonneg_of_nonpos hl.1.le (log_nonpos hl.1.le hl.2)]

namespace Width

variable (h : Width l b δ)
include h

theorem pos : 0 < b := (pow_pos h.unit.1 4).trans_le h.range.1

theorem narrow : 10^20*b ≤ l^2 := by
  linarith only [h.range.2,mul_le_mul_of_nonneg_right h.unit.2 (sq_nonneg l)]

theorem hedge : 10^10*b ≤ δ*(l/2000)^2 := by
  linarith only [h.range.2,h.pos,mul_le_mul_of_nonneg_right h.small (sq_nonneg l)]

theorem factor : (10^10*b)/(l/2000)^2 ≤ 10^17*l := by
  rw [div_le_iff₀ (pow_pos (div_pos h.unit.1 (by norm_num)) 2)]
  linarith only [h.range.2,h.pos]

theorem logarithm : log ((l/2000)/(10^10*b)) ≤ 4*(1-log l) := by
  have hp := h.unit.1
  have hb := h.pos
  have hh := log_le_log (pow_pos hp 4) h.range.1
  rw [log_pow] at hh
  rw [log_div (by positivity) (by positivity),log_div hp.ne' (by norm_num),
    log_mul (by norm_num) hb.ne']
  norm_num only [Nat.cast_ofNat] at hh
  linarith only [hh,log_nonpos hp.le (h.unit.2.trans (by norm_num)),
    log_nonneg (by norm_num : (1:ℝ) ≤ 2000),log_nonneg (by norm_num : (1:ℝ) ≤ 10^10)]

theorem display_cost (hp : Priced X M l₀ δ C) (hc : 0 ≤ C) (hs : Size l₀ δ r l) :
    Average (Paid X M (l/2000) (10^10*b)) (10^18*C*weight l) := by
  have hl := h.unit.1
  have hb := h.pos
  have he : l/2000 ≤ l₀ := by linarith only [hl,hs.outer.2,hs.anchor.1]
  apply (hp _ ⟨by positivity,he⟩ _ (by positivity) h.hedge).mono
  rw [weight_formula hl]
  have hv : 0 ≤ 1-log l := by linarith only [log_nonpos hl.le hs.unit.2]
  have hh := mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left h.logarithm (by positivity : (0:ℝ) ≤ (10^10*b)/(l/2000)^2)).trans
      (mul_le_mul_of_nonneg_right h.factor (by positivity))) hc
  linarith only [hh,mul_nonneg hc (mul_nonneg hl.le hv)]

end Width

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Wing.Collar
end
