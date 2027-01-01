module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Cost

/-! The two updates have the same width law. Visited positions can be counted by the same operation. -/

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

theorem closed : (record P).closed := by
  intro a d ha had hd j w f g he
  have hs {L : ℝ} (D : Bare F u r X η θ L) (h : D.Natural) (l : Label I Z) :
      N.eval _ (lift l (D.visit d j w.2)) g =
        Acceleration.Start.damp F (d.val-a.val) w.2.2.val *
          N.eval _ (lift l (D.visit a j w.2)) f := by
    simp only [lift,N.eval_reindex]
    apply Record.marked_closed D h a d ha had hd j w.2
    intro y
    rw [N.pre_apply,N.pre_apply]
    exact he (l,y)
  simp only [record,run,map_add,_root_.add_apply,map_sum,_root_.sum_apply,mul_add,mul_sum]
  refine congrArg₂ (· + ·) (hs _ (P.ordinary_priced _) _) ?_
  exact sum_congr rfl fun i _ => sum_congr rfl fun z _ =>
    hs _ (P.local_priced _ i z) _

def positions : Record F (State I Z F u r X) η θ (B+K) X :=
  { record P with
    used := fun w => (sites w).card
    support := by
      intro a j w f hf
      have hs {L : ℝ} (D : Bare F u r X η θ L) (l : Label I Z) :
          N.eval _ (lift l (D.visit a j w.2)) f = 0 := by
        rw [lift,N.eval_reindex]
        exact D.visit_mem _ _ _ _ fun y hy => by rw [N.pre_apply]; exact hf (l,y) hy
      simp only [record,run,map_add,_root_.add_apply,map_sum,_root_.sum_apply,hs,
        sum_const_zero,add_zero] }

theorem local_sites (n : ℕ) :
    ((record P).operation n).Local (grade fun w => (sites w).card) :=
  (positions P).operation_local n

end Activation.Route.Trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
