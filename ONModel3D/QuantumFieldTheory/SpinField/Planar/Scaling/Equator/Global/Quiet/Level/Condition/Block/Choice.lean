module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Block.Calibration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Power
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choice of moments and endpoint precision. A sufficiently large
fixed inverse power in the transverse bound pays for any prescribed
polynomial price of the two reports. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block

open Filter MeasureTheory StatisticalMechanics
open Equator.Window.Bridge (Calibration powers expense exponent)
open Equator.Window.Prediction (Profile)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {D C ν Q : ℝ}

theorem prices (a : Calibration μ D C ν) (l : ℕ) (hQ : 0 ≤ Q) :
    ∀ᶠ t : ℝ in atTop, ∃ (n : ℕ) (H : ℝ), 2 ≤ n ∧ 1 ≤ H ∧
      2 * (6*t^l*D^2) * C^2 ≤ Profile.tolerance C ν * n ∧
      512 * (t^l*D^2)^2 * expense C n^2 * (125 + 4500*Q)^2 *
        (H^25 * (1 / t^(exponent l 1)) + 2/H) ≤ 1/t := by
  let B := 125 + 4500*Q
  filter_upwards [powers a l 1 (sq_nonneg B),eventually_ge_atTop Q] with t h ht
  obtain ⟨n,H,hh,s,hl⟩ := h
  have h₁ := s.large
  have h₂ : (2:ℝ) ≤ n := by linarith only [s.radius,h₁]
  have ht' : t^l ≤ t^(96*l) := pow_le_pow_right₀ h₁ (by omega)
  have hq : B^2 ≤ (125 + 4500*t^1)^2 := by
    rw [pow_one]
    unfold B
    gcongr
  refine ⟨n,H,by exact_mod_cast h₂,hh,le_trans ?_ s.small,le_trans ?_ hl⟩
  · gcongr
  have hb : 0 ≤ B := by unfold B; positivity
  have hp : H^25 ≤ H^25 * 125^2 := le_mul_of_one_le_right (by positivity) (by norm_num)
  calc
    _ = 512 * expense C n^2 * (t^l*D^2)^2 *
          (H^25 * (B^2/t^(exponent l 1)) + 2 * B^2 / H) := by unfold B; ring
    _ ≤ _ := by
      unfold Window.Bridge.loss Window.Bridge.cost
      gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Block
end
