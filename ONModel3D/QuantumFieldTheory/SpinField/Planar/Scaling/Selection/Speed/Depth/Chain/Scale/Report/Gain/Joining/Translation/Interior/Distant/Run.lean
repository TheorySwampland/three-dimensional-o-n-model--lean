module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Distant.Label
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Trace.Shrink

/-! The unassigned branch acts by the ordinary operation whenever all local marked insertions vanish on the retained component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant

open Finset Filter Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Precision.Seed (Bare Mark)
open Activation.Record (localAtoms wordSlope row unmarkedGraph)
open Shield.Zoom (Columns)
open Translation (Tilt)
open scoped Classical Topology

variable {κ I Z A : Type} {F : Frame κ} {u r B C K B₁ C₁ K₁ : ℝ}
    {X Y M U V : Finset Site} {η b θ : Wide}
    (z : Z)

set_option maxHeartbeats 900000

variable [Fintype I] [DecidableEq I] [Fintype Z]
    {P : Kernels I Z F u r X η θ B C K} {Q : Kernels Empty Z F u r X η θ B₁ C₁ K₁}

def Idle (P : Kernels I Z F u r X η θ B C K)
    (Q : Kernels Empty Z F u r X η θ B₁ C₁ K₁) : Prop :=
  ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ j w,
    (P.ordinary ∅).run a j w = (Q.ordinary ∅).run a j w ∧
    ∀ i v, (P.localPart ∅ i v).run a j w = 0

theorem Idle.run (h : Idle P Q) (a : Wide) (ha : η.val ≤ a.val) (hb : a.val ≤ θ.val)
    (j : ℕ) (w : State Empty Z F u r X) :
    Trace.run P a j (fill I z w) =
      N.reindex (fill I z) (measurable_fill z I) (Trace.run Q a j w) := by
  obtain ⟨ho,hl⟩ := h a ha hb j w.2.2
  have h₀ : w.1.seen = ∅ := eq_empty_of_forall_notMem fun i => Empty.elim i
  have h₁ : w.1.seenᶜ = ∅ := eq_empty_of_forall_notMem fun i => Empty.elim i
  rw [Trace.run,Trace.run,h₁,sum_empty,add_zero,h₀]
  simp only [fill,Label.start,Bare.visit,ho,hl,map_zero,sum_const_zero,add_zero]
  rw [lift,lift,N.reindex_comp (Prod.mk w.1)]
  rfl

omit [Fintype I] [DecidableEq I] [Fintype Z] in
theorem fill_trim (x : N (State Empty Z F u r X)) :
    restrictMass X (N.reindex (fill I z) (measurable_fill z I) x) =
      N.reindex (fill I z) (measurable_fill z I) (restrictMass X x) := by
  refine N.ext fun f => ?_
  rw [restrict_eval,N.eval_reindex,N.eval_reindex,restrict_eval]
  refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
  rw [N.pre_apply,restrict_apply,restrict_apply,N.pre_apply]
  rfl

theorem Idle.scope (h : Idle P Q) :
    Activation.Record.Scope (shrink P (Subset.rfl : X ⊆ X)) (shrink Q (Subset.rfl : X ⊆ X))
      tracked tracked (fill I z) X where
  measurable := measurable_fill z I
  graph _ := rfl
  position _ := rfl
  outside _ _ _ _ _ _ _ hw := (hw inter_subset_right).elim
  run a ha hb j f _ w := by
    change N.eval _ (restrictMass X (Trace.run P a j (nest (Subset.rfl : X ⊆ X) (fill I z w)))) f = _
    rw [fill_nest,h.run z a ha hb,fill_trim,N.eval_reindex]
    rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Distant
end
