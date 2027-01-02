module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt.Pull
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Lens.Raw
import Mathlib.Tactic.Linarith

/-! The common equatorial direction is fixed before selecting either exterior family. Both unexpanded states remain admissible for this direction. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt

open Finset Network Network.Flow Network.Flow.Mark Spherical
open QFTInfra.Foundation (Point)
open Spherical.Mixed (Graph)
open Spherical.Mixed.Magnetic (allowed)
open Lens (View)

variable {κ : Type} [Fintype κ] {F : Frame κ} {c : Point 2} {r U d : ℝ}
    {g : Graph} {z : Atlas.Space} {o : F.Tables} {l : Grade.Gain F o}
    {b : Book κ} {η : Wide} {C A Δ : ℝ}

theorem Equatorial.admitted (hz : Equatorial z)
    (v : View F c r) (p : Grade.Raw l b η C A Δ)
    (hf : Fit F) (hp : g.Protected d F.ratio.val)
    (hd : 16*(F.protect*F.period) ≤ d)
    (hi : g.Internal d F.ratio.val) (hc : g.Clearance d F.ratio.val v.axis)
    (hu : 0 < U) (hr : v.remote U g) (k : Bool) :
    affine ℝ v.pose (g.state v.axis b p.L p.D F) ∈ allowed ℝ (Lens.pole k) z := by
  have hs : g.Clearance (d/2) F.ratio.val v.axis := by
    intro i
    linarith only [hc i,dist_nonneg (x := g.point i) (y := -v.axis)]
  have hq := Pull.second_norm (z := z) v k
  have hh := Graph.carries_state b p.D hf hp hd hi v.norm_axis hs hq
    (Pull.second_clear hz v k hu hc hr)
    (Mixed.Magnetic.Raw.agree p.exchangeable p.continuous p.conformal v.norm_axis hq)
  exact Lens.allowed_affine v.pose (Pull.domain hz v k) hh.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Cap.Occupied.Belt
end
