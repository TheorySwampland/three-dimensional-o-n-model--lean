module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Fraction
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Riemann
import Mathlib.Analysis.Convolution

/-! A site receives exactly one cell volume of the smoothing weights.
This also identifies the exact magnetic source on each lattice site,
using the absolute magnetic unit at the sampling time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame

open Critical MeasureTheory Real Set
open QFTInfra.Foundation (Point)
open Selection.Speed (spacing)
open Rigid.Special.Source.Insertion (kernel_integrable kernel_unit)
open scoped Convolution

variable {F : Frame} {f g : Point 2 → ℝ}

private def tile (F : Frame) (z : Site) : Point 2 → ℝ :=
  (Critical.cell (spacing F.t) z).indicator 1

private theorem cell_measurable (F : Frame) (z : Site) :
    MeasurableSet (Critical.cell (spacing F.t) z) :=
  (measurableSet_singleton z).preimage (measurable_translationSite _)

private theorem tile_integrable (F : Frame) (z : Site) : Integrable (F.tile z) := by
  have hp : 0 < (volume (Critical.cell (spacing F.t) z)).toReal := by
    rw [volume_cell]
    exact pow_pos (spacing _).property 3
  exact (integrable_indicator_iff (F.cell_measurable z)).mpr
    (integrableOn_const (ENNReal.toReal_pos_iff.mp hp).2.ne)

private theorem convolution (F : Frame) (z : Site) :
    (fun x => F.fraction x z) = kernel F.ρ ⋆[ContinuousLinearMap.mul ℝ ℝ] F.tile z := by
  funext x
  change (∫ y, F.portion x z y) = ∫ y, kernel F.ρ y * F.tile z (x-y)
  refine integral_congr_ae (.of_forall fun y => ?_)
  change F.portion x z y = kernel F.ρ y * F.tile z (x-y)
  by_cases h : Collision.cell (spacing F.t) (x-y) = z
  · rw [portion,ite_eq_left h,tile,Set.indicator_of_mem
      (show x-y ∈ Critical.cell (spacing F.t) z from h),Pi.one_apply,mul_one]
  rw [portion,ite_eq_right h,tile,Set.indicator_of_notMem
    (show x-y ∉ Critical.cell (spacing F.t) z from h),mul_zero]

theorem fraction_integrable (hρ : 0 < F.ρ) (z : Site) : Integrable (fun x => F.fraction x z) := by
  rw [F.convolution z]
  exact (kernel_integrable hρ).integrable_convolution _ (F.tile_integrable z)

theorem fraction_integral (hρ : 0 < F.ρ) (z : Site) :
    (∫ x, F.fraction x z) = ((exp F.t)^3)⁻¹ := by
  rw [F.convolution z,integral_convolution _ (kernel_integrable hρ) (F.tile_integrable z),
    kernel_unit hρ]
  change 1 * (∫ x, F.tile z x) = _
  rw [one_mul,tile,integral_indicator_one (F.cell_measurable z),Measure.real,volume_cell]
  change exp (-F.t)^3 = _
  rw [exp_neg,inv_pow]

def site (F : Frame) (f : Point 2 → ℝ) (z : Site) :=
  (∫ x, f x * F.fraction x z) / amp F.ν F.t

theorem site_integrable (hρ : 0 < F.ρ) (hf : Integrable f) (z : Site) :
    Integrable fun x => f x * F.fraction x z := by
  refine hf.norm.mono' (hf.aestronglyMeasurable.mul
    (F.fraction_measurable z).aestronglyMeasurable) (.of_forall fun x => ?_)
  rw [norm_mul,Real.norm_of_nonneg (fraction_mem hρ x z).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (fraction_mem hρ x z).2

theorem site_nonneg (hρ : 0 < F.ρ) (hf : 0 ≤ f) : 0 ≤ F.site f :=
  fun z => div_nonneg (integral_nonneg fun x => mul_nonneg (hf x) (fraction_mem hρ x z).1)
    (amp_pos ..).le

theorem site_mono (hρ : 0 < F.ρ) (hf : Integrable f) (hg : Integrable g) (he : f ≤ g) :
    F.site f ≤ F.site g :=
  fun z => div_le_div_of_nonneg_right (integral_mono (site_integrable hρ hf z)
    (site_integrable hρ hg z) (fun x => mul_le_mul_of_nonneg_right
      (he x) (fraction_mem hρ x z).1)) (amp_pos ..).le

theorem site_sub (hρ : 0 < F.ρ) (hf : Integrable f) (hg : Integrable g) :
    F.site (f-g) = F.site f - F.site g := by
  funext z
  simp only [site,Pi.sub_apply,sub_mul,integral_sub (site_integrable hρ hf z)
    (site_integrable hρ hg z),sub_div]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Insertion.Frame
end
