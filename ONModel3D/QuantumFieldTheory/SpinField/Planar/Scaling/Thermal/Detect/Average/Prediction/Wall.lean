module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Input
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A Gibbs wall is a valid local predictor simultaneously for all
exterior pins, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Prediction

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Prediction

variable {β : ℝ}

open MeasureTheory Filter StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum)
open NonGaussian.Threshold (boxSum_pos boxSum_mono boxDensity one_le_boxSum)
open Thermal.Dose (arm OneArm)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)} {p A D : ℝ}
    {s t : ℕ}

theorem magnetic_pos (hμ : Row β μ) (r : ℕ) : 0 < Prediction.magnetic μ r :=
  Real.sqrt_pos.2 (div_pos (hμ.boxSum_pos _) (by positivity))

theorem magnetic_sq (hμ : Row β μ) (r : ℕ) :
    Prediction.magnetic μ r ^ 2 = NonGaussian.boxSum μ r / ((r:ℝ)+1)^3 :=
  Real.sq_sqrt (div_nonneg (hμ.boxSum_pos _).le (by positivity))

theorem volume (hμ : Row β μ) (D : ℝ) (r : ℕ) :
    ((r:ℝ)+1)^3 * (D * Prediction.magnetic μ r)^2 = D^2 * NonGaussian.boxSum μ r := by
  rw [mul_pow, magnetic_sq hμ, mul_left_comm, mul_div_cancel₀ _ (by positivity)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Prediction
end
