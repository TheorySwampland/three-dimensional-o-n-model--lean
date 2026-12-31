module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Transport

/-! Build the cleared, inward part of the initial insertion on the centered
supports. Its uncentered formula already commutes with lattice shifts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber slide)
open Precision.Count (Connected)
open Acceleration.Start.Local (majorant majorant_one Coefficients)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r U T b M H : ℝ} {η θ : Wide}
    {X Y : Finset Site} {z : Site}

namespace Bare.Rooted

variable (h : η.val < θ.val) (p : Start.Local.Placement F u r U T b)
    (d : Coefficients F M)

def ordinary (H : ℝ) : Rooted F u r H η θ (majorant F T b r M) :=
  ofRows h (majorant_one F T b r d.one) (fun X _ _ a j => p.layer d X a j)

theorem ordinary_covariant (e : Register.shift z X = Y) : Covariant e
    (Bare.ofRows h (majorant_one F T b r d.one) (p.layer d X))
    (Bare.ofRows h (majorant_one F T b r d.one) (p.layer d Y)) := by
  intro a j w
  apply N.ext
  intro g
  rw [N.eval_reindex]
  refine p.layer_congr e w (N.pre (position e) (measurable_position e) g) g ?_ d a j
  intro x q
  rw [N.pre_apply]
  rfl

theorem ordinary_run (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X) :
    ((ordinary h p d H).atSupport X hx).run a j w = (p.layer d X a j).run w :=
  recover h (majorant_one F T b r d.one) (p.layer d) (fun e => ordinary_covariant h p d e)
    hx a j w

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
