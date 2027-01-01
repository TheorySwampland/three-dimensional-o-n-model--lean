module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Body

/-! Charge alphabet choices only on the disjoint gates, leaving an explicit record of each visited position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation.Route.Trace

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber)
open Precision.Seed (Bare Mark)

variable {κ I Z : Type} [Fintype I] [DecidableEq I] [Fintype Z]
    {F : Frame κ} {u r B C K : ℝ} {X Y : Finset Site} {η θ a d : Wide}

variable (P : Kernels I Z F u r X η θ B C K)

theorem cost (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val) (j : ℕ)
    (w : State I Z F u r X) :
    ‖run P a j w‖ ≤ (X.card + Slot.size F w.2.2.val) * (B+K)^(j+1) := by
  have h₀ : 0 ≤ (X.card:ℝ) + Slot.size F w.2.2.val :=
    add_nonneg (Nat.cast_nonneg _) (Acceleration.Start.cost_nonneg ..)
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add
    ((N.reindex_bound _ _ _).trans ((P.ordinary w.1.seen).visit_bound a ha hb j w.2))
    (le_trans (norm_sum_le _ _) (le_trans ?_ (P.total a ha hb j w.1.seen w.2.2)))) ?_
  · refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
    exact (N.reindex_bound _ _ _).trans (N.reindex_bound _ _ _)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left
    (pow_add_pow_le (zero_le_one.trans (P.ordinary ∅).one) P.positive (Nat.succ_ne_zero _)) h₀

def used (w : State I Z F u r X) := w.1.seen.card

omit [Fintype I] [Fintype Z] [DecidableEq I] in
theorem lift_mem (l : Label I Z) {n : ℕ} (h : l.seen.card ≤ n)
    (x : N (Mark F u r X)) : lift l x ∈ grade used n := by
  intro f hf
  rw [lift,N.eval_reindex]
  rw [show N.pre (Prod.mk l) (measurable_const.prodMk measurable_id) f = 0 from
    Table.ext fun y => by rw [N.pre_apply]; exact hf _ h,map_zero]

def record : Record F (State I Z F u r X) η θ (B+K) X where
  graph w := w.2.2.val
  measured := measurable_subtypeVal.comp (measurable_snd.comp measurable_snd)
  used := used
  run := run P
  one := (P.ordinary ∅).one.trans (le_add_of_nonneg_right P.positive)
  room := (P.ordinary ∅).room
  test := test P
  support _ _ w :=
    (grade used _).add_mem (lift_mem _ (Nat.le_succ _) _)
      ((grade used _).sum_mem fun i _ => (grade used _).sum_mem fun z _ =>
        lift_mem _ (w.1.added i z) _)
  cost _ := cost P

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
