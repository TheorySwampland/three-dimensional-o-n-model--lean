module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Joint

/-! Measurability of the static two-sided reading in both native graphs. Each projected half uses its own copy of the ordered raw program. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Borel.Raw (state)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r : ℝ}
    {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {C A Δ : ℝ}

theorem physical (p : Grade.Raw l b η C A Δ) (v : Lens.View F c r) :
    Measurable (fun x : Graph × Graph => Lens.linked p v x.1 x.2) := by
  have hf := state (δ := p.δ) p.exchangeable p.continuous b p.D F
    (measurable_fst (β := Graph)) (measurable_const (a := v.axis))
  have hg := state (δ := p.δ) p.exchangeable p.continuous b p.D F
    (measurable_snd (α := Graph)) (measurable_const (a := v.axis))
  exact paired (δ := p.δ) p.exchangeable p.continuous
    (Moving.chart hf v.pose (Lens.pole true) Lens.equator)
    (Moving.chart hg v.pose (Lens.pole false) Lens.equator)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
