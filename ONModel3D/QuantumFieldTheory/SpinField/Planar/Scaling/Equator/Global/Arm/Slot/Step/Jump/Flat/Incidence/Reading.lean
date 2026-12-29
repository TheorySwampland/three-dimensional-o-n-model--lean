module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Flat.Incidence.Definition

/-! Section integrability and a sign for the decrease of each
lower root cost when the upper arm is adjoined. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence

open MeasureTheory Set Filter Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open TwoSided Inner.Polygon Shoulder.Corner

variable {S : Finset Sweep.Site → ℝ} {b T H m A : ℝ} {f : ℝ → ℝ}

theorem measurable_pBase (S : Finset Sweep.Site → ℝ) (T m A : ℝ) :
    Measurable (pBase S T m A) :=
  measurable_inside S (K := fun _ => D T m A) (measurable_snd (measurable_D T m A))
    (Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_const.sub (measurable_const.mul measurable_id')).prodMk measurable_id'))

theorem measurable_pNeg (S : Finset Sweep.Site → ℝ) (T H m A : ℝ) (hf : Measurable f) :
    Measurable (pNeg S T H m A f) :=
  measurable_inside S (K := fun _ => J T H m A f) (measurable_snd (measurable_J T H m A hf))
    (Complex.measurableEquivRealProd.symm.measurable.comp
      ((measurable_const.sub (measurable_const.mul measurable_id')).prodMk measurable_id'))

theorem measurable_pPos (S : Finset Sweep.Site → ℝ) (T H m A : ℝ) (hf : Measurable f) :
    Measurable (pPos S T H m A f) :=
  measurable_inside S (K := fun _ => J T H m A f) (measurable_snd (measurable_J T H m A hf))
    (Complex.measurableEquivRealProd.symm.measurable.comp (hf.prodMk measurable_id'))

theorem integrable_pBase (hb : SiteBound S b) (T m A u v : ℝ) :
    IntegrableOn (pBase S T m A) (Ioo u v) :=
  Integrable.of_bound (measurable_pBase S _ _ _).aestronglyMeasurable b
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hb _ _)

theorem integrable_pNeg (hb : SiteBound S b) (T H m A : ℝ) (hf : Measurable f) (u v : ℝ) :
    IntegrableOn (pNeg S T H m A f) (Ioo u v) :=
  Integrable.of_bound (measurable_pNeg S _ _ _ _ hf).aestronglyMeasurable b
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hb _ _)

theorem integrable_pPos (hb : SiteBound S b) (T H m A : ℝ) (hf : Measurable f) (u v : ℝ) :
    IntegrableOn (pPos S T H m A f) (Ioo u v) :=
  Integrable.of_bound (measurable_pPos S _ _ _ _ hf).aestronglyMeasurable b
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hb _ _)

theorem F_nonneg (hs : StripEntropy S b) (hf : Measurable f) (T H m A : ℝ) :
    0 ≤ F S T H m A f :=
  integral_nonneg fun _ => sub_nonneg.mpr (inside_antitone hs.submod hs.site
    (measurable_D _ _ _) (measurable_J _ _ _ _ hf) subset_union_left _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Incidence
end
