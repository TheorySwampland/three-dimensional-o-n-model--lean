module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Interior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Fees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single exponential rate pays the volume of the
ring and the precision cost of every local log probability. Its
prefactor can be enlarged along the finite sequence of reports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Real (log exp)

variable {κ d D c B : ℝ}

private theorem rate (n : ℕ) (κ : ℝ) :
    1 + |log (κ^(box n).card)| ≤ (1+8*|log κ|)*(1+(n:ℝ))^3 := by
  have hc : ((box n).card:ℝ) ≤ 8*(1+(n:ℝ))^3 := by
    rw [box_card,show (8:ℝ) = 2^3 by norm_num,← mul_pow]
    push_cast
    exact pow_le_pow_left₀ (by positivity) (by linarith) 3
  have hu : 1 ≤ (1+(n:ℝ))^3 := one_le_pow₀ (by simp)
  rw [Real.log_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  linarith only [hu,mul_le_mul_of_nonneg_right hc (abs_nonneg (log κ))]

theorem payment (hd : 0 < d) (hD : 0 < D) (κ : ℝ) :
    ∃ B > (0:ℝ), ∀ B' ≥ B, Payment d D κ (d/2) B' := by
  obtain ⟨C,hC,h⟩ := Carrier.power_decay 6 hd
  let L := 1+8*|log κ|
  have hL : 0 < L := by unfold L; positivity
  refine ⟨L*D*C,by positivity,fun B' hB n => ?_⟩
  have h₀ := Real.exp_pos (-(d/2*n))
  calc
    _ ≤ L*(1+(n:ℝ))^3 * (D*(1+(n:ℝ))^3*exp (-(d*n))) :=
      mul_le_mul_of_nonneg_right (rate _ _) (by positivity)
    _ = L*D*((1+(n:ℝ))^6*exp (-(d*n))) := by ring
    _ ≤ L*D*(C*exp (-(d/2*n))) :=
      mul_le_mul_of_nonneg_left (h n (Nat.cast_nonneg _)) (by positivity)
    _ ≤ B'*exp (-(d/2*n)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hB h₀.le

theorem Payment.decay (h : Payment d D κ c B) (hD : 0 < D) (hB : 0 < B) :
    Decay d D c (2*B) := by
  intro n
  have h₁ : 1 ≤ 1 + |log (κ^(box n).card)| :=
    le_add_of_nonneg_right (abs_nonneg _)
  refine (le_mul_of_one_le_left (by positivity) h₁).trans ((h n).trans ?_)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hB.le one_le_two) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield
end
