module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance.Tower

/-! Package the physical slice and one verified transfer. This lets each
edge be transported along an equality of mesh widths before building the
whole pressure domain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance

open Reference Reference.Tuning Finset Translation.Vacuum
open scoped Classical

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {R C L : ℝ}

structure Slice (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  layer : Layer V
  state : Set V
  flip : V ≃ₗᵢ[ℝ] V
  twice : Function.Involutive flip
  commute : ∀ x, layer.sign (flip x) = flip (layer.sign x)

structure Edge (a : Slice V) (z : Slice W) (R C L : ℝ) where
  step : a.layer.Combine z.layer R C L
  symmetric : step.Symmetric
  raw : step.Raw
  linear : ‖step.first‖ ≤ L-1
  carry : ∀ x ∈ a.state, ‖x‖ ≤ R+R → step.transfer x ∈ z.state
  exchange : ∀ x ∈ a.state, ‖x‖ ≤ R+R →
    let g := a.layer
    let c := step
    Fusion.Exchange (blocks c.proximity) (Translation.Vacuum.next c.proximity g.G g.S)
      (activity g.G c.scalar.rank g.S (fun t => (c.scalar.a x t:ℂ)) (g.graph x))
      (c.r.original (c.label (c.scalar.ι x))) g.read
  decode : ∀ x ∈ a.state, ‖x‖ ≤ R+R →
    let c := step
    let l := z.layer
    ∀ t ∈ l.G.families l.S,
      a.layer.read (∏ j ∈ t, c.r.result (c.label (c.scalar.ι x)) j) =
        l.read (∏ j ∈ t, l.graph (c.transfer x) j)
  derivative : ∀ x, z.flip (step.derivative 0 x) = step.derivative 0 (a.flip x)
  balanced : ∀ x ∈ a.state, ‖x‖ ≤ R+R → mean a.flip z.flip step.transfer x ∈ z.state
  agree : ∀ x ∈ a.state, ‖x‖ ≤ R+R →
    z.layer.Z (mean a.flip z.flip step.transfer x) = z.layer.Z (step.transfer x)

structure EndPoint (a : Slice V) (R C L : ℝ) where
  E : Type
  [norm : NormedAddCommGroup E]
  [complex : NormedSpace ℂ E]
  f : E → ℂ
  ι : V →L[ℝ] E
  B : ℝ
  control : Terminal.Control f ι a.layer.Z a.layer.sign R B C L a.layer.count

attribute [instance] EndPoint.norm EndPoint.complex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Balance
end
