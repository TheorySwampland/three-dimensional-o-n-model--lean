module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Label

/-! A local contribution on an untouched letter is summed over its
possible values. The previous value vector is updated at that
position alone. The graph norm pays for all these choices. -/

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

structure Patch (I Z : Type) [Fintype I] [Fintype Z] [DecidableEq I] (F : Frame κ)
    (u r : ℝ) (X : Finset Site) (η θ : Wide) (C : ℝ) where
  run : Wide → ℕ → Finset I → I → Z → Fiber F u r X → Space F u r X
  positive : 0 ≤ C
  measured : ∀ a j S i z f, Measurable fun w => N.eval _ (run a j S i z w) f
  bound : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j S w,
    ∑ i ∈ Sᶜ, ∑ z, ‖run a j S i z w‖ ≤ (X.card + Slot.size F w.val) * C^(j+1)

namespace Patch

variable (P : Patch I Z F u r X η θ C)

def update (a : Wide) (j : ℕ) (w : State I Z F u r X) : N (State I Z F u r X) :=
  ∑ i ∈ w.1.seenᶜ, ∑ z, keep (w.1.add i z) (P.run a j w.1.seen i z w.2)

theorem update_mem (a : Wide) (j : ℕ) (w : State I Z F u r X) :
    P.update a j w ∈ grade used (used w + 1) :=
  (grade used _).sum_mem fun i _ => (grade used _).sum_mem fun z _ =>
    keep_mem _ (w.1.added i z) _

theorem update_measurable (a : Wide) (j : ℕ) (f : Table.Map (State I Z F u r X)) :
    Measurable fun w => N.eval _ (P.update a j w) f := by
  refine measurable_from_prod_countable_right fun Y => ?_
  simp only [update,map_sum,_root_.sum_apply,keep,N.eval_reindex]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun z _ =>
    P.measured a j Y.seen i z (N.pre (Prod.mk (Y.add i z)) (measurable_const.prodMk measurable_id) f)

theorem update_bound (a : Wide) (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (j : ℕ) (w : State I Z F u r X) :
    ‖P.update a j w‖ ≤ (X.card + Slot.size F w.2.val) * C^(j+1) := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (P.bound a ha hb j w.1.seen w.2))
  exact sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ => keep_bound _ _)

end Patch

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
