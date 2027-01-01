module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Complex
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Order.Activity

/-! The graph at a fixed position is the complexified projection of the common field on all positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


open Filter Metric
open Acceleration.Bundle (Sheet get get_norm)
open Acceleration.Scalar (Common Hull)
open Acceleration (rate)
variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M j : ℕ} {b C D γ L s r ρ : ℝ} {d : Acceleration.Data E F}
    {seed : I → ℝ → F → E} {step : ℝ → E → E}
    (p : Acceleration.Scalar.Common M C b D γ L s r d seed step)
    (i : I) (mask₀ : ℕ → Bool)

def curveAt (j : ℕ) (t : ℂ) : Hull E :=
  Acceleration.Scalar.extend (get (fun _ : I => E) i) (p.curve.path.B mask₀ t j)

theorem curve_regular [CompleteSpace E] (j : ℕ) (hρ : ρ < s)
    (t : ℂ) (ht : t ∈ closedBall (0:ℂ) ρ) :
    AnalyticAt ℂ (curveAt p i mask₀ j) t := by
  exact ((Acceleration.Scalar.extend (get (fun _ : I => E) i)).analyticAt _).comp
    ((p.curve.path.B_smooth mask₀ j).analyticOnNhd isOpen_ball _ (closedBall_subset_ball hρ ht))

theorem curve_real (j : ℕ) :
    ∀ᶠ x : ℝ in 𝓝 0, curveAt p i mask₀ j x = Acceleration.Scalar.embed _ (p.activity mask₀ x i j) := by
  filter_upwards [p.disk] with x hx
  rw [curveAt,← (p.curve.recover hx mask₀).2,Acceleration.Scalar.extend_embed]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal
end
