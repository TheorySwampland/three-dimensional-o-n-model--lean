module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Component.Localized

/-! Keep the chain sum absolutely convergent when reindexing each contact correction by its actual leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Network.Flow.Room (slot_eq)
open scoped Classical

variable {κ I Z J Q : Type} {F : Frame κ} {T : Tuning κ}
    {u r B C K : ℝ} {X Y V : Finset Site} {a η θ : Wide}
    {w v : Flow.Family} {m l n : ℕ}

open Acceleration.Start.Local (Row)
variable {c t : ℝ} {d : ℕ}
    {b : Contact.End F} {i : Fin d}
    {z : Table.Map (Contact.Index d)}
    {f : Table.Map (Site × Fiber F u r V)}

def piece (T : Tuning κ) (a : Wide) (c : ℝ) (b : Contact.End F) (i : Fin d)
    (z : Table.Map (Contact.Index d)) (f : Table.Map (Site × Fiber F u r V))
    (w : Flow.Family) (n : ℕ) (x : Item) :=
  (c⁻¹)^n * Contact.scalar b i z n (Flow.root w x) *
    paid a f (Contact.cell F u r V x) (edit F T b n w x)

theorem layer (p : Contact.Setup F T u) (hz : ‖z‖ ≤ K) (hc : 1 ≤ c)
    (a : Wide) (b : Contact.End F) (i : Fin d) (w : Fiber F u r V)
    (f : Table.Map (Site × Fiber F u r V)) (n : ℕ) :
    Slot.price F a.val w.val * N.eval _ ((p.layer b i a z hz V r n).row.run w)
      (Row.testAt hc (Row.depth w) f) =
    ∑ x ∈ points w.val, piece T a c b i z f w.val n x := by
  change Slot.price F a.val w.val * N.eval _ ((p.layer b i a z hz V r n).all w)
    (Row.testAt hc (Row.depth w) f) = _
  rw [← point_sum p.fit w.property.1,(p.layer b i a z hz V r n).eval_all,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [p.step_eval]
  split
  · rename_i hm
    rw [Contact.factor,← mul_assoc,mul_div_cancel₀ _ (Slot.price_pos ..).ne',mul_assoc,
      Row.testAt_apply,p.depth b n w hm,Nat.add_sub_cancel_left,
      mul_left_comm (Slot.price ..),pay,(p.support b n w hm w.property).2.1,
      ← mul_assoc,mul_comm (Contact.scalar ..)]
    rfl
  exact mul_zero _

theorem contact_sum (p : Contact.Setup F T u) (hz : ‖z‖ ≤ K) (hc : 1 ≤ c)
    (a : Wide) (b : Contact.End F) (i : Fin d) (w : Fiber F u r V)
    (f : Table.Map (Site × Fiber F u r V)) :
    HasSum (fun n => ∑ x ∈ points w.val, piece T a c b i z f w.val n x)
      (Slot.price F a.val w.val *
        N.eval _ (((p.correction b i a z hz V r).discount hc).run w) f) := by
  have h := Row.summable (fun n => (p.layer b i a z hz V r n).row)
    (Contact.Setup.sum_fee F T K) w
  let L := (ContinuousLinearMap.apply ℝ ℝ (Row.testAt hc (Row.depth w) f)).comp
    (N.eval (Site × Fiber F u r V))
  exact ((h.hasSum.mapL L).mul_left (Slot.price F a.val w.val)).congr_fun
    fun n => (layer p hz hc a b i w f n).symm

theorem drift_read {L : ℝ → ℝ} {s : NNReal}
    (e : Transfer.VectorSeries.Series L K s t) (hθ : η.val < θ.val) (hK : 1 ≤ K)
    (hf : Fit F) (a : Wide) (j : ℕ) (w : Fiber F u r V)
    (f : Table.Map (Site × Fiber F u r V)) :
    Slot.price F a.val w.val * N.eval _ ((Transfer.Drift.bare F u r V e hθ hK).run a j w) f =
      ∑ x ∈ points w.val, e.z j * paid a f (Contact.cell F u r V x) w.val := by
  change _ * N.eval _ ((Transfer.Drift.point F u r V (e.bound j)).row.run w) f = _
  rw [Transfer.Drift.point_eval,Transfer.Drift.sum,mul_sum,mul_sum,
    ← point_sum hf w.property.1]
  refine sum_congr rfl fun m _ => ?_
  split
  · rw [mul_left_comm]
    exact congrArg (e.z j * ·) (pay a f (Transfer.Shell.mark m w,w))
  rw [mul_zero,mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component
end
