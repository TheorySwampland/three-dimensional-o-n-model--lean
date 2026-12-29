module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Measurable.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Scale.Near.Row

/-! A varying window height and inclination may be read simultaneously.
Removing interval endpoints leaves the same angular cost. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Measure

open MeasureTheory Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided

variable {X : Type*} [MeasurableSpace X]

theorem price (S : Finset Sweep.Site → ℝ) (A : ℝ) {b H : X → ℝ}
    (hb : Measurable b) (hH : Measurable H) :
    Measurable (fun x => Near.row S (H x) A (b x)) := by
  let L := fun x => H x/sin (b x)
  have hL : Measurable L := hH.div (measurable_sin.comp hb)
  let g := fun x l => l * (Pose.H S (b x) A (L x) (b x) l -
    Pose.H S (b x) (2*A) (L x) (b x) l)
  have hm (r : ℝ) : Measurable (fun p : X × ℝ => Pose.H S (b p.1) r (L p.1) (b p.1) p.2) :=
    pose S (hb.comp measurable_fst) measurable_const (hL.comp measurable_fst)
      (hb.comp measurable_fst) measurable_snd
  have hg : Measurable (Function.uncurry g) := measurable_snd.mul ((hm A).sub (hm (2*A)))
  simp only [Near.row,← integral_Ioc_eq_integral_Ioo]
  exact integral_Ioc measurable_const hL hg

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Scale.Measure
end
