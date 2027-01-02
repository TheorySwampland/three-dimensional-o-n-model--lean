module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Activity

/-! Equality of the actual visited-graph kernels at each admissible width implies equality of the labelled operation. Bounds and the choice of an unused address do not affect it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : Bare F u r X η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

open Acceleration.Start (damp width width_upper Channel)
variable {K : ℝ} (E : Bare F u r X η θ K)
    (h : ∀ a : Wide, η.val ≤ a.val → a.val ≤ θ.val → ∀ i w,
      D.visit a i w = E.visit a i w)
set_option maxHeartbeats 1000000

include h

theorem same_insert (n k j : ℕ) :
    (D.operation n).insert k j = (E.operation n).insert k j := by
  rw [← marked_operation,← marked_operation,operation,operation]
  by_cases hk : k < max n X.card
  · simp only [dite_eq_left hk]
    refine ContinuousLinearMap.ext fun x => N.ext fun f => ?_
    rw [Channel.push_eval,Channel.push_eval]
    refine congrArg (N.eval _ x) (Table.ext fun w => ?_)
    let a := width D.room (max n X.card) (k+1)
    let c := damp F ((θ.val-η.val)/(max n X.card:ℕ)) w.2.val
    change N.eval _ (c • D.visit a j w) f = N.eval _ (c • E.visit a j w) f
    rw [h a (width_lower ..) (width_upper ..)]
  simp only [dite_eq_right hk]

theorem same_operation (n : ℕ) : D.operation n = E.operation n := by
  have hi := funext fun k => funext fun j => same_insert D E h n k j
  exact congrArg (fun f => Acceleration.Start.Operation.mk (D.operation n).relax f) hi

theorem same_recipe : D.recipe S = E.recipe S := by
  unfold Bare.recipe
  rw [funext (same_operation D E h)]

omit [Fintype A] in
theorem same_activity :
    Seed.activity D S J U W t v = Seed.activity E S J U W t v := by
  unfold Seed.activity
  rw [same_recipe D (Seed.augment S) E h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
