module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Quiet.Together

/-! Combine the two graph restrictions at the label level. The mark update and the exact set of visited positions are both preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark valid)
open scoped Classical
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}
open Network.Flow.Room
open Acceleration.Start Acceleration.Start.Transfer
open Acceleration.Start.Contact (Setup result)
open Acceleration.Start.Local.Row (testAt testAt_apply depth)
variable {hv : X ⊆ V} {hw : X ⊆ W}
    {f : Table.Map (Site × Fiber F u r V)} {g : Table.Map (Site × Fiber F u r W)}
    {T : Tuning κ} {c t : ℝ} {l : ℕ}

variable [Fintype I] [DecidableEq I] [Fintype Z]
theorem only_new_bulk (P : Kernels I Z F u r V η θ B C K)
    (Q : Kernels I Z F u r W η θ B C K)
    (h : ∀ S, Together I Z hv hw (P.ordinary S) (Q.ordinary S))
    (hl : ∀ S i z, Across hv hw (P.localPart S i z) (Q.localPart S i z)) :
    Activation.Record.Scope (record P) (shrink Q hw) tracked tracked (nest hv) X where
  measurable := measurable_nest hv
  graph _ := rfl
  position := tracked_nest hv
  outside a _ _ i f hf w hn := by
    simp only [record,run,map_add,_root_.add_apply,map_sum,_root_.sum_apply]
    rw [out (P.ordinary _) a i w.2 hf hn]
    rw [zero_add]
    exact sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => out _ a i w.2 hf hn _
  run a ha hd j f hf w := by
    simp only [record,shrink,restrict_eval,run,nest,map_add,_root_.add_apply,map_sum,_root_.sum_apply]
    refine congrArg₂ (· + ·) (h _ a ha hd j w w.1 f hf) ?_
    exact sum_congr rfl fun i _ => sum_congr rfl fun z _ =>
      (hl _ i z).visit ha hd j w (w.1.add i z) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
