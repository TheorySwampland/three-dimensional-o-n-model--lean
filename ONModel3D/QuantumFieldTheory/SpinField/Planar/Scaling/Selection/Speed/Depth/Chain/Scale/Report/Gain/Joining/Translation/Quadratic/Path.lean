module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Order
import Mathlib.Analysis.Calculus.DSlope

/-! Keep the same base law and all physical sites. The auxiliary analytic parameter has zero first derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic

open Reference Finset Filter Metric
open scoped Classical Topology

variable {A : Type} [MeasurableSpace A] {σ δ K : ℝ} {t : ℂ}
    {f : ℂ → ℂ} {Z : Tilt A} {T : ℕ → Tilt A} {v : A → ℂ → ℂ}

def path (σ : ℝ) (z : ℂ) : ℂ := σ * z^2

def pull (σ : ℝ) (f : ℂ → ℂ) := f ∘ path σ

theorem path_zero (σ : ℝ) : path σ 0 = 0 := by simp [path]

theorem path_real (σ z : ℝ) : path σ z = ↑(σ * z^2) := by simp [path]

theorem path_analytic (σ : ℝ) (z : ℂ) : AnalyticAt ℂ (path σ) z :=
  analyticAt_const.mul (analyticAt_id.pow _)

theorem pull_analytic (hf : AnalyticAt ℂ f (path σ t)) : AnalyticAt ℂ (pull σ f) t :=
  hf.comp (path_analytic σ t)

theorem pull_zero (hf : AnalyticAt ℂ f 0) (σ : ℝ) : AnalyticAt ℂ (pull σ f) 0 :=
  pull_analytic (by rwa [path_zero])

theorem pull_real (hf : RealNear f) (σ : ℝ) : RealNear (pull σ f) := by
  have he : Tendsto (fun z : ℝ => σ*z^2) (𝓝 0) (𝓝 0) := by
    simpa using! (continuous_const.mul (continuous_id.pow 2) :
      Continuous (fun z : ℝ => σ*z^2)).tendsto 0
  filter_upwards [he.eventually hf] with z hz
  simpa only [pull,Function.comp_apply,path_real] using hz

def trial (σ : ℝ) (Z : Tilt A) : Tilt A where
  base := Z.base
  zone := Z.zone
  u i a := pull σ (Z.u i a)
  off i hi a z := Z.off i hi a _
  zero i a := by rw [pull,Function.comp_apply,path_zero,Z.zero]
  analytic i a := pull_zero (Z.analytic i a) _
  real i a := pull_real (Z.real i a) _

theorem path_norm (hσ : |σ| ≤ 1) (ht : ‖t‖ ≤ 1) : ‖path σ t‖ ≤ ‖t‖ := by
  rw [path,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (by positivity) hσ).trans (pow_le_of_le_one (norm_nonneg _) ht (by decide))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Quadratic
end
