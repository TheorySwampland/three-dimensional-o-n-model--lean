module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Closed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Crop

/-! Keep the original state space and narrow the site count in the operator bound. -/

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
open Acceleration.Start.Local (Row budget budget_nonneg region site)
open Acceleration.Start.Contact (PointRow length_le)
open Acceleration.Start.Transfer
open scoped NNReal
variable (P : Kernels I Z F u r X η θ B C K)

structure Cheap (Y : Finset Site) : Prop where
  direct : ∀ S, Small Y (P.ordinary S)
  marked : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j S (w : Fiber F u r X),
    ∑ i ∈ Sᶜ, ∑ z, ‖(P.localPart S i z).run a j w‖ ≤ budget F Y w.val * K^(j+1)

variable {P}

def low (hp : Cheap P Y) : Record F (State I Z F u r X) η θ (B+K) Y where
  graph := (record P).graph
  measured := (record P).measured
  used := used
  run := run P
  one := (record P).one
  room := (record P).room
  test := test P
  support := (record P).support
  cost a ha hb j w := by
    have hh : ‖lift w.1 ((P.ordinary w.1.seen).visit a j w.2)‖ ≤ budget F Y w.2.2.val * B^(j+1) :=
      (N.reindex_bound _ _ _).trans ((N.reindex_bound _ _ _).trans (hp.direct _ a j w.2.2))
    refine (norm_add_le _ _).trans ((add_le_add hh
      ((norm_sum_le _ _).trans (le_trans ?_ (hp.marked a ha hb j w.1.seen w.2.2)))).trans ?_)
    · refine sum_le_sum fun i _ => (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
      exact (N.reindex_bound _ _ _).trans (N.reindex_bound _ _ _)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left
      (pow_add_pow_le (zero_le_one.trans (P.ordinary ∅).one) P.positive (Nat.succ_ne_zero _))
      (budget_nonneg ..)

theorem low_closed (hp : Cheap P Y) : (low hp).closed :=
  closed P

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
