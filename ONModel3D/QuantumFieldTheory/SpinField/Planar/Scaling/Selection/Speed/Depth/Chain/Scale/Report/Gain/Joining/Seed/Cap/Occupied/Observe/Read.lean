module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Vary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Combine

/-! Read a joint raw scalar when the two exterior graphs and the middle graph all vary. The selected equatorial chart is a Borel function of the middle graph alone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Spherical.Mixed.Borel.Raw (Moving state)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open scoped Classical

variable {κ X : Type} [Fintype κ] [MeasurableSpace X] {F : Frame κ} {c : Point 2} {r : ℝ}
    {b : Book κ} {o : F.Tables} {l : Grade.Gain F o} {η : Wide} {C A Δ : ℝ}

theorem moving_read (p : Grade.Raw l b η C A Δ) (v : Lens.View F c r)
    {J g u : X → Graph} (hJ : Measurable J) (hg : Measurable g) (hu : Measurable u)
    {z : X → Atlas.Space} (hz : Measurable z) :
    Measurable (fun x => Belt.joined p v (J x) (z x) (g x) (u x)) := by
  have hj := state (δ := p.δ) p.exchangeable p.continuous b p.D F hJ hz
  have h₁ := state (δ := p.δ) p.exchangeable p.continuous b p.D F hg
    (measurable_const (a := v.axis))
  have h₂ := state (δ := p.δ) p.exchangeable p.continuous b p.D F hu
    (measurable_const (a := v.axis))
  have h₃ := varying_chart h₁ v.pose (measurable_const (a := Lens.pole true)) hz
  have h₄ := varying_chart h₂ v.pose (measurable_const (a := Lens.pole false)) hz
  exact paired (δ := p.δ) p.exchangeable p.continuous hj (multiply h₃ h₄)

theorem middle_read (p : Grade.Raw l b η C A Δ) (v : Lens.View F c r) (M : Model F)
    {J g u : X → Graph} (hJ : Measurable J) (hg : Measurable g) (hu : Measurable u) :
    Measurable (fun x => Belt.joined p v (J x) (Belt.axis M (J x)) (g x) (u x)) :=
  moving_read p v hJ hg hu ((Belt.measurable_common _ _).comp hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Observe
end
