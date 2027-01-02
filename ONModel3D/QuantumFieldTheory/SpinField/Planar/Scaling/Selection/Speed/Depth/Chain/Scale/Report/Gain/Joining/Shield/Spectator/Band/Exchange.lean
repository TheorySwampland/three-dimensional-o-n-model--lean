module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Band.Fringe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Measure.Product

/-! Exchange the edge response and the passive letter as normal measures. Only scalar evaluation against a jointly Borel table enters the interchange. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band

open Network Network.Flow Filter MeasureTheory Set
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Start.Transfer
open Acceleration.Start (damp damp_bound price_damp)
open Acceleration.Support (Carrier Fiber Space joined)
open scoped Classical Topology NNReal

variable {κ : Type} {F : Frame κ} {u v r : ℝ} {X : Finset Site}
    {i : Site} {a a' θ χ : Wide} {w z : Flow.Family} {first : Bool}

variable {η : Wide} {B : ℝ} {m : Space F v r {i}} {d : N (Site × Fiber F u r X)}

def cross (v : ℝ) (i : Site) (a χ : Wide) (f : Table.Map (Site × Fiber F u r X)) :
    Table.Map (Fiber F v r {i} × Fiber F u r X) :=
  N.pre (fun p => ((a,p.2.val),p.1))
    ((measurable_const.prodMk (measurable_subtypeVal.comp measurable_snd)).prodMk measurable_fst)
    (paste F v r i false χ (Shell.test f i))

theorem cross_eval (f : Table.Map (Site × Fiber F u r X)) (z : Fiber F v r {i})
    (t : Fiber F u r X) :
    N.slice z (cross v i a χ f) t =
      N.slice (a,t.val) (paste F v r i false χ (Shell.test f i)) z := by
  rw [N.slice_apply,cross,N.pre_apply,N.slice_apply]

def probe (a χ : Wide) (f : Table.Map (Site × Fiber F u r X)) (z : Fiber F v r {i}) :=
  Slot.price F χ.val z.val • N.slice z (cross v i a χ f)

def after (v : ℝ) (i : Site) (a χ : Wide) (w : Flow.Family)
    (f : Table.Map (Site × Fiber F u r X)) (d : N (Site × Fiber F u r X)) :=
  Slot.price F a.val w • N.average (N.reindex Prod.snd measurable_snd d) (cross v i a χ f)

theorem after_at (z : Fiber F v r {i}) (f : Table.Map (Site × Fiber F u r X)) :
    Slot.price F χ.val z.val * after v i a χ w f d z =
      Slot.price F a.val w * N.eval _ d (N.pre Prod.snd measurable_snd (probe a χ f z)) := by
  change Slot.price F χ.val z.val *
    (Slot.price F a.val w * N.average (N.reindex Prod.snd measurable_snd d) (cross v i a χ f) z) = _
  rw [N.average_apply,N.eval_reindex,probe,map_smul,map_smul,smul_eq_mul,mul_left_comm]

theorem after_eval (m : Space F v r {i}) (d : N (Site × Fiber F u r X))
    (f : Table.Map (Site × Fiber F u r X)) :
    N.eval _ m (after v i a χ w f d) = Slot.price F a.val w * N.eval _ d (focus a χ m f) := by
  rw [after,map_smul,smul_eq_mul,← N.eval_product,← N.product_swap,N.eval_push,
    N.eval_product,N.eval_reindex]
  refine congrArg (Slot.price F a.val w * ·) (congrArg (N.eval _ d) (Table.ext fun p => ?_))
  rw [N.pre_apply,N.average_apply,focus_at,attach_value]
  refine congrArg (N.eval _ m) (Table.ext fun z => ?_)
  rw [N.slice_apply,N.pull_apply,one_mul,cross,N.pre_apply,N.slice_apply]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Band
end
