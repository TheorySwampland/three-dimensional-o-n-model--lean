module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Admission
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Independent
import Mathlib.Tactic.Linarith

/-! Place both original states on the common admissible domain using the raw compatibility relation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens

open Finset Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Magnetic (allowed)

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r U d : ℝ} {g : Graph}
variable {o : F.Tables} {l : Grade.Gain F o} {b : Book κ} {η : Wide} {C A Δ : ℝ}

theorem View.admitted_raw (v : View F c r) (p : Grade.Raw l b η C A Δ)
    (hf : Fit F) (hp : g.Protected d F.ratio.val)
    (hd : 16*(F.protect*F.period) ≤ d)
    (hi : g.Internal d F.ratio.val) (hc : g.Clearance d F.ratio.val v.axis)
    (hu : 0 < U) (hr : v.remote U g) (k : Bool) :
    affine ℝ v.pose (g.state v.axis b p.L p.D F) ∈ allowed ℝ (Lens.pole k) equator := by
  have hs : g.Clearance (d/2) F.ratio.val v.axis := by
    intro i
    linarith only [hc i,dist_nonneg (x := g.point i) (y := -v.axis)]
  have hh := Graph.carries_state b p.D hf hp hd hi v.norm_axis hs (v.second_norm k)
    (v.second_clear k hu hc hr) (Mixed.Magnetic.Raw.agree p.exchangeable p.continuous p.conformal v.norm_axis (v.second_norm k))
  exact allowed_affine v.pose (v.domain k) hh.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens
end
