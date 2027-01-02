module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Variation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Sensor

/-! A bounded representative evaluated at a fixed sensor word costs its bound times the actual probability of that word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact

open Finset MeasureTheory Reference Critical
open UniqueCFT.Report (Law)
open Shield.Zoom (signedMass)
open scoped Classical

variable {B : Type} [Fintype B] [MeasurableSpace B] [MeasurableSingletonClass B]
    (P : Sensor (Field 2) B) (μ : FieldLaw 2) {M : Finset Site}
    {f : Field 2 → ℝ} {L : ℝ}

theorem signed_le (hf : ∀ x, |f x| ≤ L) (p : ↥M → B) :
    |signedMass P μ M f p| ≤ L * entries (P.draw μ) M p := by
  let a := fun ω => (Law.array (fun i : ↥M => P.read ω i.val)).mass p
  have hm : Measurable a := Meet.Mixing.Private.measurable P M p
  have hi : Integrable a μ.toMeasure := by
    refine (integrable_const (μ := μ.toMeasure) (1:ℝ)).mono' hm.aestronglyMeasurable
      (.of_forall fun ω => ?_)
    exact (Real.norm_of_nonneg (Law.positive ..).le).trans_le (Law.le_one ..)
  rw [Sensor.draw_entries,← integral_const_mul,signedMass]
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) (hi.const_mul L) (.of_forall fun ω => ?_))
  change |a ω * f ω| ≤ L * a ω
  have ha : 0 ≤ a ω := (Law.positive ..).le
  rw [abs_mul,abs_of_nonneg ha,mul_comm]
  exact mul_le_mul_of_nonneg_right (hf ω) ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Mask.Exact
end
