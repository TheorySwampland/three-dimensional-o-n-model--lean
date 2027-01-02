module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Aperture.Mark

/-! The genuine width schedule in each derivative term depends only on the affordable number of insertions. Enlarging the aperture commutes with every step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start (Source Token Recipe includeCell drop Insertion Channel damp width)
open Acceleration.Support (Space Fiber)
open Precision.Seed (Bare Mark Embeds embed project)
open scoped Classical Topology

variable {κ : Type} {G : Frame κ} {η θ : Wide} {u₁ u r B₁ B : ℝ}
    {X Y : Finset Site} {k l n : ℕ}
    (hu : u₁ ≤ u)
    {D : Bare G u₁ r X η θ B₁} {Q : Bare G u r X η θ B}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {S : Source G u₁ r θ V} {T : Source G u r θ V}

set_option maxHeartbeats 900000

variable {hu}

theorem Corresponds.channel (h : Corresponds hu D Q)
    (hx : X.card ≤ n) (hk : k < n) (i : ℕ) (x : N (Mark G u₁ r X)) :
    (Q.channel hx hk i).push (enter G r X hu x) =
      enter G r X hu ((D.channel hx hk i).push x) := by
  refine N.ext fun f => ?_
  rw [Channel.push_eval,enter,N.eval_reindex,N.eval_reindex,Channel.push_eval]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply]
  change N.eval _ (damp G ((θ.val-η.val)/n) w.2.val •
    Q.visit (width Q.room n (k+1)) i (mark hu w)) f =
    N.eval _ (damp G ((θ.val-η.val)/n) w.2.val •
      D.visit (width D.room n (k+1)) i w) (N.pre (mark hu) (measurable_mark hu) f)
  rw [h.visit (Acceleration.Start.width_lower ..) (Acceleration.Start.width_upper ..),
    ← map_smul,enter,N.eval_reindex]

theorem Corresponds.step (h : Corresponds hu D Q)
    (hk : k < n) (i : ℕ) (x : N (Mark G u₁ r X)) :
    (Q.operation n).insert k i (enter G r X hu x) =
      enter G r X hu ((D.operation n).insert k i x) := by
  have ht : k < max n X.card := hk.trans_le (le_max_left ..)
  simp only [Bare.operation,dite_eq_left ht]
  exact h.channel _ _ _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Aperture
end
