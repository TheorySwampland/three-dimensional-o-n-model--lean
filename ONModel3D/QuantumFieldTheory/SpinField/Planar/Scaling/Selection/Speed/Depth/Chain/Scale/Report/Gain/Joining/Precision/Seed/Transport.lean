module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Inclusion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Movement
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Transition

/-! The two operations agree on normal functionals as soon as
they agree on individual diagrams. No finite-support approximation
in the variation norm is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed

open MeasureTheory Network Network.Flow
open Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (tag chart Token measurable_tag measurable_chart)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u r B : ℝ} {X Y : Finset Site}
    {η θ : Wide} {l k m n : ℕ}

open Acceleration.Start (Insertion Channel damp width)

namespace Bare

variable {D : Bare F u r X η θ B} {T : Insertion F u r X η θ B}

def Agrees (D : Bare F u r X η θ B) (T : Insertion F u r X η θ B) : Prop :=
  ∀ a i w, D.visit a i (mark w) = embed F u r X (T.run a i w)

theorem pass_embed (D : Bare F u r X η θ B) (T : Insertion F u r X η θ B)
    (n : ℕ) (μ : N (Token F u r X)) :
    D.pass n (embed F u r X μ) = embed F u r X (T.pass n μ) := by
  apply N.ext
  intro f
  rw [pass,N.eval_push,embed,N.eval_reindex,N.eval_reindex,Insertion.pass,N.eval_push]
  apply congrArg (N.eval _ μ)
  refine Table.ext fun w => ?_
  rw [N.pre_apply,N.pull_apply,N.pull_apply,N.pre_apply]
  rfl

theorem Agrees.channel_embed (h : D.Agrees T) (hx : X.card ≤ n) (hk : k < n)
    (i : ℕ) (μ : N (Token F u r X)) :
    (D.channel hx hk i).push (embed F u r X μ) =
      embed F u r X ((T.channel hx hk i).push μ) := by
  apply N.ext
  intro f
  rw [Channel.push_eval,embed,N.eval_reindex,N.eval_reindex,Channel.push_eval]
  apply congrArg (N.eval _ μ)
  refine Table.ext fun w => ?_
  rw [N.pre_apply]
  change N.eval _ (damp F ((θ.val-η.val)/n) (chart w).val •
    D.visit (width D.room n (k+1)) i (mark w)) f =
    N.eval _ (damp F ((θ.val-η.val)/n) (chart w).val •
      T.run (width T.room n (k+1)) i w) (N.pre mark measurable_mark f)
  rw [h _ _ _,← map_smul,embed,N.eval_reindex]

theorem Agrees.insert_embed (h : D.Agrees T) (hk : k < n) (i : ℕ)
    (μ : N (Token F u r X)) : (D.operation n).insert k i (embed F u r X μ) =
      embed F u r X ((T.operation n).insert k i μ) := by
  have hl : k < max n X.card := hk.trans_le (le_max_left _ _)
  simp only [operation,Insertion.operation,dite_eq_left hl]
  exact h.channel_embed _ _ _ _

end Bare

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed
end
