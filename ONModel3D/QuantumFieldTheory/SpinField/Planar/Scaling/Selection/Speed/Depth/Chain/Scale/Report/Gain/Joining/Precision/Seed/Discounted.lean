module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Restore

/-! The contraction on the number of new marks commutes with the
choice of a centered representative of the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber slide)
open Precision.Count (Connected)
open Acceleration.Start.Local (majorant majorant_one Coefficients Row)
open scoped Classical NNReal

variable {κ : Type} {F : Frame κ} {u r U T b M H c : ℝ} {η θ : Wide}
    {X Y : Finset Site} {z : Site}

namespace Bare.Rooted

variable (h : η.val < θ.val) (p : Start.Local.Placement F u r U T b)
    (hc : 1 ≤ c) (d : Coefficients F M)

def discounted (H : ℝ) : Rooted F u r H η θ (majorant F T b r M) :=
  ofRows h (majorant_one F T b r d.one)
    (fun X _ _ a j => (p.layer d X a j).discount hc)

theorem discounted_covariant (e : Register.shift z X = Y) : Covariant e
    (Bare.ofRows h (majorant_one F T b r d.one) (fun a j => (p.layer d X a j).discount hc))
    (Bare.ofRows h (majorant_one F T b r d.one) (fun a j => (p.layer d Y a j).discount hc)) := by
  intro a j w
  apply N.ext
  intro g
  rw [N.eval_reindex]
  let f := N.pre (position e) (measurable_position e) g
  exact p.layer_congr e w (Row.testAt hc (Row.depth w) f)
    (Row.testAt hc (Row.depth (slide e w)) g)
    (Row.testAt_slide hc e w f g (by
      intro x q
      unfold f
      rw [N.pre_apply]
      rfl)) d a j

theorem discounted_run (hx : Connected H X) (a : Wide) (j : ℕ) (w : Fiber F u r X) :
    ((discounted h p hc d H).atSupport X hx).run a j w =
      ((p.layer d X a j).discount hc).run w :=
  recover h (majorant_one F T b r d.one) (fun Y a j => (p.layer d Y a j).discount hc)
    (fun e => discounted_covariant h p hc d e) hx a j w

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
