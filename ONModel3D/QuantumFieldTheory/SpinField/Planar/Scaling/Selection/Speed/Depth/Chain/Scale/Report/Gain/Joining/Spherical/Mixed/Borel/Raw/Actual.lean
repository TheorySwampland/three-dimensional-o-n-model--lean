module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw.Slice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Raw.Sample

/-! Take the physical scalar on the same moving graph without invoking a probability law or positivity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw

open Network Network.Flow Network.Flow.Mark Spherical
open Spherical.Mixed (Graph)
open Critical.Interaction (Kernel)
open scoped Classical

variable {X : Type} [MeasurableSpace X] {K : Kernel 2} {δ : ℝ}
    {κ : Type} [Fintype κ] {F : Frame κ}

theorem actual (hx : Spherical.Moment.Exchangeable K)
    (hc : ∀ n l, ContinuousOn (K n l) {x | Function.Injective x})
    (b : Book κ) (D : Module.End ℝ (κ → ℝ)) (F : Frame κ)
    {z : X → Atlas.Space} {g : X → Graph} (hz : Measurable z) (hg : Measurable g) :
    Measurable (fun x => (g x).value (z x) b (Grade.law K δ) D F) := by
  refine state (δ := δ) hx hc b D F hg hz (fun _ => Grade.law K δ) ?_
  intro α y hy t
  exact moment hx hc hy t

theorem measurable_value {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide}
    {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ) :
    Measurable (fun q : Atlas.Space × Graph => q.2.value q.1 b p.L p.D F) :=
  actual p.exchangeable p.continuous b p.D F measurable_fst measurable_snd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Borel.Raw
end
