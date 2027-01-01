module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Visit

/-! The same comparison of registered bare kernels transports the ordinary and every marked branch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Carrier)
open Precision.Seed (Bare Mark)
open scoped Classical

variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ}
    {X V W : Finset Site} {η θ a d : Wide}

open Activation.Record (Inside Scope)

def Across (hv : X ⊆ V) (hw : X ⊆ W)
    (P : Bare F u r V η θ B) (Q : Bare F u r W η θ B) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i (w : Fiber F u r X)
    f g, Relates hv hw f g →
      N.eval _ (P.run a i (enlarge hv w)) f = N.eval _ (Q.run a i (enlarge hw w)) g

variable {hv : X ⊆ V} {hw : X ⊆ W}

theorem Across.add {P : Bare F u r V η θ B} {Q : Bare F u r W η θ B}
    {P' : Bare F u r V η θ C} {Q' : Bare F u r W η θ C}
    (h : Across hv hw P Q) (h' : Across hv hw P' Q') : Across hv hw (P.add P') (Q.add Q') := by
  intro a ha hd i w f g he
  simp only [Bare.add,map_add,_root_.add_apply,h a ha hd i w f g he,h' a ha hd i w f g he]

theorem Across.visit {P : Bare F u r V η θ B} {Q : Bare F u r W η θ B}
    (h : Across hv hw P Q) (ha : η.val ≤ a.val) (hd : a.val ≤ θ.val)
    (j : ℕ) (w : State I Z F u r X) (l : Label I Z)
    {f : Table.Map (State I Z F u r V)} (hf : Inside tracked X f) :
    N.eval _ (lift l (P.visit a j (nest hv w).2)) f =
      N.eval _ (lift l (Q.visit a j (nest hw w).2))
        (restrictTest W (N.pre (nest hv) (measurable_nest hv) f)) := by
  simp only [lift,Bare.visit,N.eval_reindex]
  exact h a ha hd j w.2.2 _ _ (inspect_related hv hw (S := w.2.1 ∩ X) inter_subset_right l hf)

variable [Fintype I] [DecidableEq I] [Fintype Z]

theorem bridge (P : Kernels I Z F u r V η θ B C K)
    (Q : Kernels I Z F u r W η θ B C K)
    (h : ∀ S, Across hv hw (P.ordinary S) (Q.ordinary S))
    (hl : ∀ S i z, Across hv hw (P.localPart S i z) (Q.localPart S i z)) :
    Scope (record P) (shrink Q hw) tracked tracked (nest hv) X where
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
    refine congrArg₂ (· + ·) ((h _).visit ha hd j w w.1 hf) ?_
    exact sum_congr rfl fun i _ => sum_congr rfl fun z _ =>
      (hl _ i z).visit ha hd j w (w.1.add i z) hf

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
