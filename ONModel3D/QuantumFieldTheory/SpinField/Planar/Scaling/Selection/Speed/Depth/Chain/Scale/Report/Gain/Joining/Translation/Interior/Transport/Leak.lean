module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Transport.Identity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Join.Restore
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Splice.Test

/-! The difference between the ordinary evolution and the actual derivative is priced at a strictly larger width. It is a table on the original unlabelled graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice

open Network Network.Flow Finset MeasureTheory Filter
open Acceleration.Support (Fiber Space)
open Scaling.Selection.Letter.Period.Magnetic (N)
open Shield.Frontier.Letter.Activation.Record
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X V : Finset Site}
    {a β χ : Wide} {z : Site}

local notation "Obs" => Table.Map (Fiber F u r X)
set_option maxHeartbeats 1100000

open Precision.Seed (Bare)

variable {η θ : Wide} {B : ℝ} (D : Bare F u r X η θ B)
    (ha : η.val ≤ a.val) (hθ : a.val ≤ θ.val) (hb : a.val < β.val)

def transferRow (k : ℕ) : Obs →L[ℝ] Obs :=
  (responseChannel D ha hθ hb k).act.comp (N.pre Prod.snd measurable_snd)

theorem transfer_value (k : ℕ) (f : Obs) (w : Fiber F u r X) :
    Slot.price F β.val w.val * transferRow D ha hθ hb k f w =
      Slot.price F a.val w.val * N.eval _ (D.run a k w) (fixed f) :=
  response_value D ha hθ hb w f k

def rowDefect (A : ℕ → Obs →L[ℝ] Obs) (f g : ℝ → Obs) (n : ℕ) : Obs :=
  (∑ j ∈ range (n+1), A j (Arc.coeff 0 f (n-j))) - (n+1) • Arc.coeff 0 g (n+1)

theorem rowDefect_value (f g : ℝ → Obs) (n : ℕ) (w : Fiber F u r X) :
    Slot.price F β.val w.val * rowDefect (transferRow D ha hθ hb) f g n w =
      Slot.price F a.val w.val *
        (∑ j ∈ range (n+1), N.eval _ (D.run a j w) (fixed (Arc.coeff 0 f (n-j)))) -
      Slot.price F β.val w.val * (((n+1:ℕ):ℝ) * Arc.coeff 0 g (n+1) w) := by
  rw [rowDefect,← Table.eval_apply,map_sub,map_sum,map_nsmul,nsmul_eq_mul,
    mul_sub,mul_sum,mul_sum]
  exact congrArg (· - _) (sum_congr rfl fun j _ => transfer_value D ha hθ hb j _ w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Splice
end
