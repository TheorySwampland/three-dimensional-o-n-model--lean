module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Marginal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array

/-! Project a common signed observation onto any specified set of letters. The test stays inside the field integral throughout the projection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw


open MeasureTheory Reference Critical Finset
open UniqueCFT.Report (Law)
open Shield.Zoom (signedMass signed_trial)
open Activation.Record (marginal forgetWord)
open scoped Classical

variable {A : Type} [Fintype A] [Nonempty A] [MeasurableSpace A]
    {Z : Translation.Tilt A} {P : Reference.Sensor (Field 2) A}
    {μ : FieldLaw 2} {v : Field 2 → ℝ} {Y : Finset Site}

theorem project_signed (hv : Integrable v μ.toMeasure) (hy : Y ⊆ Z.zone) (p : ↥Y → A) :
    marginal Z (signedMass P μ Z.zone v) Y p = signedMass P μ Y v p := by
  let e : ↥Y ↪ ↥Z.zone :=
    ⟨fun i => ⟨i.val,hy i.property⟩,fun _ _ he => Subtype.ext (congrArg (fun i : ↥Z.zone => i.val) he)⟩
  have he (w : ↥Z.zone → A) : forgetWord Z Y w = w ∘ e := by
    funext i
    change Translation.complete Z.zone w i.val = _
    exact dite_eq_left (hy i.property)
  let f (x : ↥Y → A) : ℝ := if x = p then 1 else 0
  have ht := signed_trial (P := P) (V := Z.zone) hv (fun w => f (w ∘ e))
  rw [marginal,← show ∑ w, signedMass P μ Z.zone v w * f (w ∘ e) =
      ∑ w, if forgetWord Z Y w = p then signedMass P μ Z.zone v w else 0 by
        simp only [he,f,mul_ite,mul_one,mul_zero],← ht]
  refine integral_congr_ae (.of_forall fun ω => congrArg (· * v ω) ?_)
  refine ((Precision.restrict_array (fun i : ↥Z.zone => P.read ω i.val) e).mean f).trans ?_
  simp only [f,Law.mean,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
