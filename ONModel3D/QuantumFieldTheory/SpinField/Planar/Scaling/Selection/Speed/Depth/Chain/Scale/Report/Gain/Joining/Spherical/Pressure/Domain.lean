module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Stack
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Tower

/-! State spaces may keep distinct coordinates for a graph and its representation on the sphere. Only consistent states are assigned the measured partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure


open Reference Reference.Tuning Finset Translation.Vacuum
open Real (exp log)
open scoped Classical

variable {V : ℕ → Type} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {N : ℕ} {R C L : ℝ}

structure Domain (V : ℕ → Type) [∀ i, NormedAddCommGroup (V i)]
    [∀ i, NormedSpace ℝ (V i)] (N : ℕ) (R C L : ℝ) where
  layer : ∀ i, Layer (V i)
  state : ∀ i, Set (V i)
  step : ∀ i, i < N → Layer.Combine (layer i) (layer (i+1)) R C L
  symmetric : ∀ i h, (step i h).Symmetric
  raw : ∀ i h, (step i h).Raw
  linear : ∀ i h, ‖(step i h).first‖ ≤ L-1
  carry : ∀ i h, ∀ x ∈ state i, ‖x‖ ≤ R+R → (step i h).transfer x ∈ state (i+1)
  exchange : ∀ i h, ∀ x ∈ state i, ‖x‖ ≤ R+R →
    let g := layer i
    let c := step i h
    Fusion.Exchange (blocks c.proximity) (Translation.Vacuum.next c.proximity g.G g.S)
      (activity g.G c.scalar.rank g.S (fun t => (c.scalar.a x t:ℂ)) (g.graph x))
      (c.r.original (c.label (c.scalar.ι x))) g.read
  decode : ∀ i h, ∀ x ∈ state i, ‖x‖ ≤ R+R →
    let c := step i h
    let l := layer (i+1)
    ∀ t ∈ l.G.families l.S,
      (layer i).read (∏ j ∈ t, c.r.result (c.label (c.scalar.ι x)) j) =
        l.read (∏ j ∈ t, l.graph (c.transfer x) j)
  E : Type
  [norm : NormedAddCommGroup E]
  [complex : NormedSpace ℂ E]
  f : E → ℂ
  ι : V N →L[ℝ] E
  B : ℝ
  terminal : Terminal.Control f ι (layer N).Z (layer N).sign R B C L (layer N).count

attribute [instance] Domain.norm Domain.complex

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure
end
