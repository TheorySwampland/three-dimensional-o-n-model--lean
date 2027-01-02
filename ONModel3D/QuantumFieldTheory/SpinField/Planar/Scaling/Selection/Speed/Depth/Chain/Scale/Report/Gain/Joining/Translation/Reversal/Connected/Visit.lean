module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Connected.Erase

/-! Without marked sites the restricted chart visits exactly the ordinary bare representative at each step. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace

open Finset Network Network.Flow MeasureTheory
open scoped Classical
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (marked marked_closed)
variable {κ I Z : Type} {F : Frame κ} {u r B C K : ℝ} {X Y V : Finset Site}
    {η θ a b : Wide}
set_option maxHeartbeats 500000

variable [Fintype Z] (P : Kernels Empty Z F u r X η θ B C K)
    {B₁ : ℝ} (D : Bare F u r X η θ B₁)
    (h : ∀ S (a : Wide), η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
      (P.ordinary S).run a i w = D.run a i w)

include h in
theorem erase_visit (a : Wide) (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (i : ℕ) (w : State Empty Z F u r X)
    (f : Table.Map (Mark F u r X)) :
    N.eval _ ((shrink P (Subset.rfl : X ⊆ X)).run a i w) (N.pre erase measurable_erase f) =
      N.eval _ (D.visit a i (erase w)) f := by
  let hx : X ⊆ X := Subset.rfl
  have he : (nest hx w).1.seenᶜ = ∅ :=
    eq_empty_of_forall_notMem fun i => Empty.elim i
  change N.eval _ (restrictMass X (run P a i (nest hx w))) _ = _
  rw [restrict_eval,run,he,sum_empty,add_zero]
  simp only [lift,Bare.visit,N.eval_reindex,h _ a ha hb]
  refine congrArg (N.eval _ (D.run a i w.2.2)) (Table.ext fun y => ?_)
  rw [N.pre_apply,N.pre_apply,restrict_apply,retain_self,one_mul,N.pre_apply,N.pre_apply]
  exact congrArg f (erase_step (nest hx w).1 w y)

include h in
theorem erase_scope :
    Activation.Record.Scope (marked D) (shrink P (Subset.rfl : X ⊆ X))
      Prod.fst tracked erase X where
  measurable := measurable_erase
  graph _ := rfl
  position _ := rfl
  outside a _ _ i f hf w hw := by
    change N.eval _ (D.visit a i w) f = 0
    rw [Bare.visit,N.eval_reindex]
    refine (congrArg _ (show N.pre (Bare.track w.1) (Bare.measurable_track w.1) f = 0 from
      Table.ext fun y => ?_)).trans (map_zero _)
    rw [N.pre_apply]
    apply hf
    rw [Bare.track]
    split
    · exact fun hy => hw ((subset_insert ..).trans hy)
    exact hw
  run a ha hb i f _ w := (erase_visit P D h a ha hb i w f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace
end
