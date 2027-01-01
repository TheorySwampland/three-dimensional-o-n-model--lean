module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Update
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Velocity

/-! Add the original insertion on the current graph to the local
terms activating new values. Discard the position only after the
pointwise choice of operator. -/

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

open Label (State used keep keep_mem keep_bound)
open Precision.Seed (Bare)

namespace Patch

variable (P : Patch I Z F u r X η θ C) (D : Finset I → Bare F u r X η θ B)

def original (D : Finset I → Bare F u r X η θ B) (a : Wide) (j : ℕ)
    (w : State I Z F u r X) : N (State I Z F u r X) :=
  keep w.1 (N.reindex Prod.snd measurable_snd ((D w.1.seen).run a j w.2))

omit [DecidableEq I] in
theorem original_measurable (a : Wide) (j : ℕ) (f : Table.Map (State I Z F u r X)) :
    Measurable fun w => N.eval _ (original D a j w) f := by
  refine measurable_from_prod_countable_right fun Y => ?_
  simp only [original,keep,N.eval_reindex]
  exact (D Y.seen).test a j (N.pre Prod.snd measurable_snd
    (N.pre (Prod.mk Y) (measurable_const.prodMk measurable_id) f))

def total : Record F (State I Z F u r X) η θ (B+C) X where
  graph w := w.2.val
  measured := measurable_subtypeVal.comp measurable_snd
  used := used
  run a j w := original D a j w + P.update a j w
  one := (D ∅).one.trans (le_add_of_nonneg_right P.positive)
  room := (D ∅).room
  test a j f := by
    simp only [map_add,_root_.add_apply]
    exact (original_measurable D a j f).add (P.update_measurable a j f)
  support a j w := (grade used _).add_mem (keep_mem _ (Nat.le_succ _) _) (P.update_mem a j w)
  cost a ha hb j w := by
    have hh : ‖original D a j w‖ ≤ (X.card + Slot.size F w.2.val) * B^(j+1) :=
      (keep_bound _ _).trans ((N.reindex_bound _ _ _).trans ((D w.1.seen).cost a ha hb j w.2))
    exact (norm_add_le _ _).trans ((add_le_add hh (P.update_bound a ha hb j w)).trans
      (by rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (pow_add_pow_le (zero_le_one.trans (D ∅).one) P.positive (Nat.succ_ne_zero _))
            (add_nonneg (Nat.cast_nonneg _) (cost_nonneg ..))))

def slice (Y : Label I Z) (f : Table.Map (State I Z F u r X)) :=
  N.pre (Prod.mk Y) (measurable_const.prodMk measurable_id) f

theorem total_eval (a : Wide) (j : ℕ) (w : State I Z F u r X)
    (f : Table.Map (State I Z F u r X)) :
    N.eval _ ((P.total D).run a j w) f =
      N.eval _ ((D w.1.seen).run a j w.2) (N.pre Prod.snd measurable_snd (slice w.1 f)) +
      ∑ i ∈ w.1.seenᶜ, ∑ z, N.eval _ (P.run a j w.1.seen i z w.2)
        (slice (w.1.add i z) f) := by
  simp only [total,original,update,keep,map_add,_root_.add_apply,
    map_sum,_root_.sum_apply,N.eval_reindex,slice]

end Patch

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
