module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Marked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Band.Program
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Support

/-! The old leg, volume and marked operations preserve the visited region together with its pin labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare Mark valid)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region)
open Acceleration.Start.Transfer
open Translation.Reversal.Monomial (unassigned)
open scoped Classical NNReal

variable {κ Z : Type} {F : Frame κ} {T : Tuning κ}
    {V Y X : Finset Site} {S R : Finset ↥V} {i : ↥V}
    {B C K u r b t : ℝ} {η θ a : Wide} {s : ℝ≥0}
    {D : Bare F u r X η θ B} {D' : Bare F u r X η θ C}

set_option maxHeartbeats 900000

variable [Fintype Z] {P : Kernels ↥V Z F u r X η θ B C K}

def Keeps (P : Kernels ↥V Z F u r X η θ B C K) : Prop :=
  ∀ a j w, Sound w → ∀ f : Table.Map (State ↥V Z F u r X),
    (∀ y, Sound y → f y = 0) → N.eval _ (run P a j w) f = 0

theorem combine (ho : ∀ S, Step S S (P.ordinary S))
    (hm : ∀ S i z, Step S (insert i S) (P.localPart S i z)) : Keeps P := by
  intro a j w hw f hf
  rw [run,map_add,_root_.add_apply,map_sum,_root_.sum_apply]
  refine add_eq_zero_iff_eq_neg.mpr ?_
  have h₀ : N.eval _ (lift w.1 ((P.ordinary w.1.seen).visit a j w.2)) f = 0 := by
    rw [lift,N.eval_reindex]
    exact ho _ a j _ hw _ (fun y hy => by rw [N.pre_apply]; exact hf _ hy)
  rw [h₀,eq_comm,neg_eq_zero]
  refine sum_eq_zero fun i _ => ?_
  rw [map_sum,_root_.sum_apply]
  refine sum_eq_zero fun z _ => ?_
  rw [lift,N.eval_reindex]
  exact hm _ i z a j _ hw _ (fun y hy => by rw [N.pre_apply]; exact hf _ hy)

open Network.Flow.Room (Ample)
open Acceleration.Start
open Acceleration.Start.Transfer.RealArc (Rates)
variable {G : Frame κ} {c : ℝ} {o : F.Tables} {g : G.Tables}
    {x : ℝ → Table.Map F.Tone} {y : ℝ → Table.Map G.Tone}
    {e : Acceleration.Start.Local.Repricing F G c η o g x y}
    {ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Nonempty κ] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {d : ℕ} {W : Values} {sol : F.Solvable ι T d o W}
    {hK : 0 ≤ K} {hc : 1 ≤ c} {v : ℝ → Fin d → ℝ}
    {M : Rates} {m₁ : ℝ}
    (A : Seam.Full e sol hK hc v u r M m₁ t)
    (h : Ample G T K) (hs : Acceleration.Start.Contact.Setup G T u)
    (hb : Bulk.Size G u r b) (hw : η.val < θ.val)
    (E : Z → ↥V → Band.Input G T u r b η θ C s t) (hC : 1 ≤ C) (hτ : 0 < s)

theorem keeps (X : Finset Site) :
    Keeps (Band.Trace.program A h hs hb hw (Cell.choose r V) E hC hτ X) := by
  refine combine (fun S => ?_) (fun S i z => marked hb hτ hw hC (E z) S i)
  change Step S S (settled A h hs hb hw ((Cell.choose r V).measurable S none) X)
  unfold settled
  refine Step.add (Step.add (quiet fun hx => onLegs_retain A h hs hw hx hx) ?_)
    (quiet fun hx => correction_retain A hw hx hx)
  exact ordinary hb (NNReal.coe_pos.mp ((norm_nonneg t).trans_lt A.stage.bulk_small))
    hw A.stage.bulk_one A.stage.bulk (RealArc.bulk_law e sol hc v h hs hb) S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
