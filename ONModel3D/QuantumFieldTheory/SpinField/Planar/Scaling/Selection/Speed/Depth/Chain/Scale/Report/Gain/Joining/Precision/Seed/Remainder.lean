module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Addition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Evaluated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Local.Resum

/-! Keep any remaining localized terms at the same center and subtract
only their actual action. The ordinary part then sums to the base row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open Network Network.Flow Acceleration
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Count (Connected)
open scoped Classical NNReal

variable {κ : Type} {F : Frame κ} {u r B C H : ℝ} {η θ : Wide} {X : Finset Site}

open Acceleration.Start.Local (Coefficients)
open Acceleration.Start.Local.Coefficients (Values)

namespace Bare.Rooted

variable {U T b M t : ℝ} {s : ℝ≥0}
    (h : η.val < θ.val) (p : Start.Local.Placement F u r U T b)
    (J : Rooted F u r H η θ C)
    {d : Coefficients F M} {f : ℝ → Values F}

theorem ordinary_reverse (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (hx : Connected H X) (a : Wide) (w : Fiber F u r X) :
    HasSum (fun j => (-t)^j • ((ordinary h p d H).atSupport X hx).run a j w)
      ((p.signed X a (f 0).1 (f 0).2).run w) := by
  simp only [ordinary_run]
  exact p.reverse hd ht a w

theorem remainder_reverse (hd : d.Taylor f s t) (ht : ‖t‖ < (s : ℝ))
    (hx : Connected H X) (a : Wide) (w : Fiber F u r X) :
    HasSum (fun j => (-t)^j •
        ((((ordinary h p d H).add J).atSupport X hx).run a j w -
          (J.atSupport X hx).run a j w))
      ((p.signed X a (f 0).1 (f 0).2).run w) := by
  simp only [add_run,add_sub_cancel_right]
  exact ordinary_reverse h p hd ht hx a w

end Bare.Rooted

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
