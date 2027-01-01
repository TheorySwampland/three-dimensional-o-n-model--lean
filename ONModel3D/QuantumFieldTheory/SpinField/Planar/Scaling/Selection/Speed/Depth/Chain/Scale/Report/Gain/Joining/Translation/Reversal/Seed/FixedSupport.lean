module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.SingleRow

/-! Projecting two ambient inputs to their common support gives identical activations whenever they agree on tests confined to that support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Shuffle (advance splitAt)
open scoped Classical
variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {η θ : Wide} {B : ℝ} {X : Finset Site}
    (D : Record F W η θ B X)

theorem Scope.same {D : Record F W η θ B X} {C : ℝ} {Y Z : Finset Site}
    {E : Record F W η θ C Z} {sites : W → Finset Site}
    (s : Scope D E sites sites id Y) {x y : ℕ → N W}
    (h : ∀ l, Equivalent sites Y id measurable_id (x l) (y l))
    (hd : D.closed) (he : E.closed) (hm : Measurable sites) (n : ℕ) :
    D.activation x sites hm Y n = D.activation y sites hm Y n := by
  have e (l) : Equivalent sites Y id s.measurable (y l) (y l) := by
    intro f _
    exact congrArg (N.eval _ (y l)) (Table.ext fun w => by rw [N.pre_apply,id_eq])
  exact (s.project h hd he hm hm n).trans (s.project e hd he hm hm n).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
