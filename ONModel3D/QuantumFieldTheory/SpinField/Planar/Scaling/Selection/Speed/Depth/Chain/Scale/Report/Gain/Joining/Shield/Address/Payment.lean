module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Address.Contact

/-! The restored point price equals a sum over the original unnumbered items, with the same chain discount at either width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address

open Network Network.Flow Finset MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Acceleration.Start
open Acceleration.Start.Local (budget budget_nonneg Row)
open Stress.Fixed.Construction.Mesh.Root (embed)
open scoped Classical

variable {κ : Type} {F : Frame κ} {T : Tuning κ}
    {u v r B C K H c t : ℝ} {X Y U V : Finset Site} {a η θ : Wide}
    {w z : Flow.Family} {n m : ℕ} {i : Item} {x y : Site}

variable {d : ℕ} {q : Table.Map (Contact.Index d)}

def charge (v : ℝ) (T : Tuning κ) (a : Wide) (c : ℝ) (b : Contact.End F) (j : Fin d)
    (q : Table.Map (Contact.Index d)) (f : Table.Map (Site × Fiber F u r X))
    (w : Flow.Family) (n : ℕ) (i : Item) :=
  (c⁻¹)^n * Contact.scalar b j q n (Flow.root w i) *
    paid a f (report F u v r X i) (edit F T b n w i)

theorem amount_at (v : ℝ) (p : Contact.Setup F T u) (hq : ‖q‖ ≤ K) (hc : 1 ≤ c)
    (a : Wide) (b : Contact.End F) (j : Fin d) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) (n : ℕ) :
    Slot.price F a.val w.val *
      N.eval _ (pointSum v (p.layer b j a q hq X r n) w) (Row.testAt hc (Row.depth w) f) =
    ∑ i ∈ points w.val, charge v T a c b j q f w.val n i := by
  rw [← point_sum p.fit w.property.1,point_eval,mul_sum]
  refine sum_congr rfl fun m _ => ?_
  rw [p.step_eval]
  split
  · rename_i hm
    let y := (atPoint v m w,(Contact.result T b n m w).2)
    have he : Slot.price F a.val (Contact.result T b n m w).2.val * f y =
        paid a f (atPoint v m w) (Contact.result T b n m w).2.val := pay a f y
    rw [Contact.factor,← mul_assoc,mul_div_cancel₀ _ (Slot.price_pos ..).ne',mul_assoc,
      fixed_apply,Row.testAt_apply]
    change Contact.scalar b j q n (Contact.entry m w.val) *
      (Slot.price F a.val (Contact.result T b n m w).2.val * ((c⁻¹)^(Row.depth
      (Contact.result T b n m w).2-Row.depth w) * f y)) = _
    rw [p.depth b n w hm,Nat.add_sub_cancel_left,mul_left_comm (Slot.price ..),he,
      (p.support b n w hm w.property).2.1,← mul_assoc,mul_comm (Contact.scalar ..)]
    rfl
  exact mul_zero _

theorem charge_sum (v : ℝ) (p : Contact.Setup F T u) (hq : ‖q‖ ≤ K) (hc : 1 ≤ c)
    (a : Wide) (b : Contact.End F) (j : Fin d) (w : Fiber F u r X)
    (f : Table.Map (Site × Fiber F u r X)) :
    HasSum (fun n => ∑ i ∈ points w.val, charge v T a c b j q f w.val n i)
      (Slot.price F a.val w.val *
        N.eval _ (((correction v p b j a q hq X r).discount hc).run w) f) := by
  have h := Slice.summable (fun n => point v (p.layer b j a q hq X r n))
    (Contact.Setup.sum_fee F T K) w
  let L := (ContinuousLinearMap.apply ℝ ℝ (Row.testAt hc (Row.depth w) f)).comp
    (N.eval (Site × Fiber F u r X))
  exact ((h.hasSum.mapL L).mul_left (Slot.price F a.val w.val)).congr_fun
    fun n => (amount_at v p hq hc a b j w f n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Component.Address
end
