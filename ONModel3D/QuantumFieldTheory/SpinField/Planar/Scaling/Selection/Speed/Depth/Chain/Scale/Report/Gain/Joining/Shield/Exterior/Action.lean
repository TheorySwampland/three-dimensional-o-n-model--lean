module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Width

/-! The actual insertion is linear on width-compatible observations. At a given width this follows from the narrow bound at an intermediate width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior

open Finset Network Network.Flow
open Acceleration.Start (damp)
open Scaling.Selection.Letter.Period.Magnetic (N)
open scoped Classical

variable {κ W : Type} [MeasurableSpace W] {F : Frame κ}
    {B : ℝ} {η θ : Wide} {X : Finset Site} (D : Record F W η θ B X)

variable (hD : D.Natural)

include hD in
theorem step_eq (i : ℕ) (x : space D) (a : Band η θ) (w : W) :
    D.insertRow a i (x.val a) w = N.eval W (D.run a i w) (x.val a) := by
  simpa only [extend_eq] using D.insertRow_eq hD (extends_width D x) a a.property.1 a.property.2 i w

def step (hD : D.Natural) (i : ℕ) : space D →ₗ[ℝ] space D where
  toFun x := ⟨fun a => D.insertRow a i (x.val a),by
    intro a b hab w
    rw [step_eq D hD,step_eq D hD]
    exact (hD a b a.property.1 hab b.property.2 i w _ _ (x.property a b hab)).symm⟩
  map_add' := by
    intro x y
    apply ext D
    intro a w
    change D.insertRow a i (x.val a+y.val a) w =
      D.insertRow a i (x.val a) w + D.insertRow a i (y.val a) w
    have hh := step_eq D hD i (x+y) a w
    exact hh.trans ((map_add (N.eval W (D.run a i w)) (x.val a) (y.val a)).trans
      (congrArg₂ (· + ·) (step_eq D hD i x a w).symm (step_eq D hD i y a w).symm))
  map_smul' := by
    intro c x
    apply ext D
    intro a w
    change D.insertRow a i (c • x.val a) w = c * D.insertRow a i (x.val a) w
    exact (step_eq D hD i (c • x) a w).trans
      ((map_smul (N.eval W (D.run a i w)) c (x.val a)).trans
        (congrArg (c * ·) (step_eq D hD i x a w).symm))

theorem step_at (hD : D.Natural) (i : ℕ) (x : space D) (a : Band η θ) (w : W) :
    valueAt D a (step D hD i x) w = N.eval W (D.run a i w) (valueAt D a x) :=
  step_eq D hD i x a w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record.Exterior
end
