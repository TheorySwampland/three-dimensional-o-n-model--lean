module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Pass

/-! Replacing isolated components and decoding allowed parent
products preserve the measured real partition, up to the extracted
vacuum factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp)
open scoped Classical Topology

variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {R C L : ℝ}

namespace Layer

variable {g : Layer V}

open Fusion (Registration Exchange)
variable {h : Layer W}

namespace Combine

variable (c : Combine g h R C L)

structure Compatible : Prop where
  exchange : ∀ x, ‖x‖ ≤ R+R → Exchange (blocks c.proximity)
    (Translation.Vacuum.next c.proximity g.G g.S)
    (activity g.G c.scalar.rank g.S (fun i => (c.scalar.a x i:ℂ)) (g.graph x))
    (c.r.original (c.label (c.scalar.ι x))) g.read
  decode : ∀ x, ‖x‖ ≤ R+R → ∀ t ∈ h.G.families h.S,
    g.read (∏ i ∈ t, c.r.result (c.label (c.scalar.ι x)) i) =
      h.read (∏ i ∈ t, h.graph (c.transfer x) i)

theorem factor (hc : c.Compatible) {x : V} (hx : ‖x‖ ≤ R+R) :
    g.Z x = exp (g.count * g.pressure c.scalar.a x) * h.Z (c.transfer x) :=
  c.r.factor (c.scalar.at_real hx) c.scalar.separate c.tracks
    (hc.exchange x hx) (hc.decode x hx) g.positive

end Combine

end Layer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
