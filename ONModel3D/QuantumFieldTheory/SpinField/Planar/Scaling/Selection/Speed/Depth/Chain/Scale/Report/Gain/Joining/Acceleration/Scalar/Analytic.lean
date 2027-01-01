module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Derivative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Analytic

/-! A real analytic graph law produces one complex family for
all stopping levels. The budget and rate are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar

open Filter
open scoped Topology

open Complex
open scoped ComplexConjugate

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 850000

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

variable {M : ℕ} {C b D γ : ℝ} {d : Data E F}
    {start : ℝ → F → E} {advance : ℝ → E → E}

structure Curve (M : ℕ) (C b D γ L s r : ℝ) (d : Data E F)
    (start : ℝ → F → E) (advance : ℝ → E → E) where
  seed : ℂ → Hull F → Hull E
  step : ℂ → Hull E → Hull E
  seed_form : Form start seed
  step_form : Form advance step
  path : Family M C b D γ L s r (fun _ => tower d) seed (fun t _ => step t)

variable [CompleteSpace E] [CompleteSpace F]

theorem analytic (hs : Budget M C b D γ) (hb : d.Bounds C b D γ)
    (hi : AnalyticAt ℝ (Function.uncurry start) 0)
    (ha : AnalyticAt ℝ (Function.uncurry advance) 0)
    (hj : ∀ x, fderiv ℝ (Function.uncurry start) 0 (0,x) = d.J x)
    (he : ∀ j x, fderiv ℝ (Function.uncurry advance) 0 (0,x) = d.A j x)
    (hz : start 0 0 = 0) (hu : ∀ᶠ t in 𝓝 (0:ℝ), advance t 0 = 0) :
    ∃ L s r, Nonempty (Curve M C b D γ L s r d start advance) := by
  obtain ⟨f,hf⟩ := form hi
  obtain ⟨g,hg⟩ := form ha
  obtain ⟨L,s,r,h⟩ := analytic_family hs (tower_bounds d hs.nonneg hs.pos hb)
    hf.analytic hg.analytic (hf.partial_eq hi hj) (fun j => hg.partial_eq ha (he j))
    (hf.origin hz) (hg.axis hu) (fun j => (extend (d.Q j)).differentiable)
    (fun j => (extend (d.S j)).differentiable) (fun j => (extend (d.R j)).differentiable)
  exact ⟨L,s,r,⟨f,g,hf,hg,h.some⟩⟩


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Scalar
end
