module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Shuffle.Reprice

/-! The repricing identity of each bare kernel gives the normal
identity for all frozen sets of activated letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (cost_nonneg)

variable {κ I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
    {F : Frame κ} {η θ : Wide} {u r B C : ℝ} {X : Finset Site}

open Label (State)
open Precision.Seed (Bare)
open Acceleration.Start (damp)

namespace Patch

variable (P : Patch I Z F u r X η θ C)
    (D : Finset I → Bare F u r X η θ B)

omit [Fintype I] [DecidableEq I] in
theorem compatible (hd : ∀ S, (D S).Natural) : Compatible D := by
  intro a b ha hab hb j S w f g he
  have hh := congrArg (fun m => N.eval _ m f) (hd S a b ha.le hab hb j w)
  simp only [Bare.reprice,N.eval_push,map_smul,_root_.smul_apply,smul_eq_mul] at hh
  refine Eq.trans ?_ hh
  refine congrArg _ (Table.ext fun y => ?_)
  rw [N.pull_apply]
  exact (he y).symm

theorem combine (hp : P.Priced) (hd : ∀ S, (D S).Natural) :
    (P.total D).Natural := P.natural D hp (compatible D hd)

end Patch

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
