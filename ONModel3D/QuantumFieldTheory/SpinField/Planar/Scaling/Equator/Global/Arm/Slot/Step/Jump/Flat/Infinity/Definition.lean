module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.End.Cap

/-! # The fixed displacement at the end of a wide strip

In the limit the width tends to infinity while the vertical displacement
stays fixed. Each end is measured only up to half the flat margin. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity

open MeasureTheory Set Filter Real
open scoped Topology ComplexConjugate
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Shoulder.Corner TwoSided

variable {S : Finset Sweep.Site → ℝ} {b R e p d L K : ℝ}

def step (e L y : ℝ) : ℝ := if y < L then 0 else e

theorem measurable_step (e L : ℝ) : Measurable (step e L) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

def read (S : Finset Sweep.Site → ℝ) (e L y : ℝ) :=
  inside S (Shoulder.Corner.front (4*L) (step e L)) (Complex.mk 0 (-y))

def fee (S : Finset Sweep.Site → ℝ) (e L : ℝ) :=
  ∫ y in Ioo 0 (L/2), read S e L y

theorem measurable_read (S : Finset Sweep.Site → ℝ) (e L : ℝ) :
    Measurable (read S e L) := by
  apply measurable_inside S (K := fun _ => Shoulder.Corner.front (4*L) (step e L))
    (measurable_snd (measurable_front _ (measurable_step e L)))
  exact Complex.measurableEquivRealProd.symm.measurable.comp
    (measurable_const.prodMk measurable_id'.neg)

theorem integrable_read (hb : SiteBound S b) (e L u v : ℝ) :
    IntegrableOn (read S e L) (Ioo u v) :=
  Integrable.of_bound (measurable_read S e L).aestronglyMeasurable b
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact inside_bound hb _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Slot.Step.Jump.Flat.Infinity
end
