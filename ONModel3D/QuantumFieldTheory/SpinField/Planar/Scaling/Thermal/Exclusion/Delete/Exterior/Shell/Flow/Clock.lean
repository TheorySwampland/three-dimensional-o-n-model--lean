module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow.Displacement

/-! Assign a fixed clock to every possible insertion point. The
resulting spatial map never depends on the list of existing labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow

open QFTInfra.Foundation QFTInfra.CFT
open Stress.Geometry
open Stress.WardFlux
open Matrix Filter
open scoped Classical Topology ContDiff

variable {x y w : Point 2} {s t ρ : ℝ} {j : Fin 3}
variable {f : Point 2 → ℝ}

theorem smooth_den (j : Fin 3) (h : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun x => Chart.den j (f x) x) := by
  have hr : ContDiff ℝ ∞ (fun x : Point 2 => radius x^2) :=
    StressTensor.Charge.Window.radius_square_smooth
  exact (contDiff_const.sub ((contDiff_const.mul h).mul
    (contDiff_apply ℝ (fun _ => ℝ) j))).add ((h.pow 2).mul hr)

theorem smooth (h : ContDiff ℝ ∞ f) (hd : 0 < Chart.den j (f x) x) :
    ContDiffAt ℝ ∞ (change j f) x := by
  have hr : ContDiff ℝ ∞ (fun x : Point 2 => radius x^2) :=
    StressTensor.Charge.Window.radius_square_smooth
  have hv : ContDiff ℝ ∞ (fun y : Point 2 => y - (f y * radius y^2) • axis j) :=
    contDiff_id.sub ((h.mul hr).smul contDiff_const)
  exact ((smooth_den j h).contDiffAt.inv hd.ne').smul hv.contDiffAt

def clock (ρ t : ℝ) (x : Point 2) := t*ρ⁻¹ * base x

def chart (ρ t : ℝ) := change 2 (clock ρ t)

def scale (ρ t : ℝ) (x : Point 2) := Chart.den 2 (clock ρ t x) x

def frame (ρ t : ℝ) (x : Point 2) := Chart.rotor 2 (clock ρ t x) x

theorem clock_smooth (ρ t : ℝ) : ContDiff ℝ ∞ (clock ρ t) :=
  contDiff_const.mul base_smooth

theorem chart_smooth (hd : 0 < scale ρ t x) : ContDiffAt ℝ ∞ (chart ρ t) x :=
  smooth (clock_smooth ρ t) hd

theorem clock_derivative (ρ t : ℝ) (x w : Point 2) :
    fderiv ℝ (clock ρ t) x w = t*ρ⁻¹ * fderiv ℝ base x w := by
  have hf := (base_smooth.differentiable (by simp) x).hasFDerivAt.const_mul (t*ρ⁻¹)
  exact DFunLike.congr_fun hf.fderiv w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flow
