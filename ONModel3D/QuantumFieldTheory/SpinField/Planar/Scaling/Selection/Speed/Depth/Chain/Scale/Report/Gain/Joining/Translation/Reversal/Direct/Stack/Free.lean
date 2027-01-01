module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Curve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Neighborhood

/-! The zero menu still activates the insertion kernel. Its complex seed has one common radius before projecting to any input. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack

open Filter Metric Acceleration
open Acceleration.Bundle (Sheet get)
open Acceleration.Scalar (Hull Common embed)
open scoped Topology

variable {I E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : ℕ} {b C D γ L s r : ℝ} {d : Acceleration.Data E F}
    {seed : I → ℝ → F → E} {step : ℝ → E → E}
    (p : Scalar.Common M C b D γ L s r d seed step)

def freeAt (i : I) (z : ℂ) : Hull E :=
  Scalar.extend (get (fun _ : I => E) i) (p.curve.seed z 0)

theorem free_radius [CompleteSpace E] :
    ∃ ε > (0:ℝ), ∀ i, ∀ z ∈ ball (0:ℂ) ε, AnalyticAt ℂ (freeAt p i) z := by
  let L := ContinuousLinearMap.inl ℂ ℂ (Hull (Sheet I F))
  have ha : AnalyticAt ℂ (Function.uncurry p.curve.seed) (L 0) := by
    rw [map_zero]; exact p.curve.seed_form.analytic
  have hb : AnalyticAt ℂ (fun z => p.curve.seed z 0) 0 := ha.comp
    (ContinuousLinearMap.analyticAt (𝕜 := ℂ) (E := ℂ) (F := ℂ × Hull (Sheet I F)) L 0)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hb.eventually_analyticAt
  exact ⟨ε,hε,fun i _ hz => ((Scalar.extend (get (fun _ : I => E) i)).analyticAt _).comp (he hz)⟩

theorem free_real [CompleteSpace E] :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i, freeAt p i t = embed E (seed i t 0) := by
  filter_upwards [p.first.near 0] with t ht i
  have hz := p.curve.seed_form.read t 0
  rw [map_zero] at hz
  rw [freeAt,hz,Scalar.extend_embed]
  exact congrArg (embed E) (ht 0 (by rw [norm_zero,zero_mul]) i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Stack
end
