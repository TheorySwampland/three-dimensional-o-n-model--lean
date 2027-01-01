module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance.Slice
import Mathlib.Tactic.Positivity

/-! Keeping the decoder reserve gives a common complex disk for
every slice with a bound that decays exponentially in its size. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance


open Reference Finset Translation.Vacuum Fusion
open Real (exp)
open scoped Classical

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ} {g : Layer V} {h : Layer W}

variable (c : Layer.Combine g h R C L)

def Spare := c.r.Priced c.K c.Y (c.sizing.α-1) c.sizing.l

theorem bounded (h' : Spare c) (k : ℕ) :
    Cauchy.Disk (slice c k) (5*R) (exp (-(k:ℝ))*(2*(2*c.B))) := by
  have hb := c.sizing.lower
  refine ⟨by positivity,analytic c k,fun x hx => ?_⟩
  have hp := envelope c.sizing (c.scalar.small x hx) c.scalar.separate (c.initial x hx)
  have hs := portion h' hp (M := group c k) (k := k) (fun _ ht => group_mem c ht)
  exact assemble c.site (M := group c k) (q := fun t => t.biUnion c.r.site)
    (fun _ ht => c.r.support _ (group_mem c ht).1) (fun t => ∏ j ∈ t, c.label x j)
    (by positivity) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Distance
end
