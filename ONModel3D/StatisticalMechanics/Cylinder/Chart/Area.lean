module

public import ONModel3D.StatisticalMechanics.Cylinder.Chart.Slice
import Mathlib.Tactic

/-! Solid angle in central coordinates, obtained by interchanging the radial and transverse integrals. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart

open MeasureTheory Set Filter Rotor
open scoped Pointwise ENNReal Topology

variable {N L : ℕ+}

open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

variable {A : Set (Spin N)}

theorem radial_mass (N : ℕ+) {x : ℝ} (hx : 0 < x) :
    (N.val : ℝ≥0∞) * (∫⁻ r in Ioo 0 x, ENNReal.ofReal (r ^ (N.val - 1))) =
      ENNReal.ofReal (x ^ N.val) := by
  have h := Measure.volumeIoiPow_apply_Iio (N.val - 1) (⟨x, hx⟩ : Ioi (0:ℝ))
  rw [Measure.volumeIoiPow, withDensity_apply _ measurableSet_Iio,
    setLIntegral_subtype measurableSet_Ioi _ (fun r : ℝ => ENNReal.ofReal (r ^ (N.val - 1))),
    image_subtype_val_Ioi_Iio, Nat.sub_add_cancel N.pos, Nat.cast_pred N.pos,
    sub_add_cancel] at h
  have hN : (0:ℝ) < N.val := by exact_mod_cast N.pos
  rw [h, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hN.le, mul_div_cancel₀ _ hN.ne']

def sectionMass (A : Set (Spin N)) (r : ℝ) (y : Field N) : ℝ≥0∞ :=
  (slice A r).indicator (fun _ => ENNReal.ofReal (r ^ (N.val - 1))) y

theorem measurable_sectionMass (ha : MeasurableSet A) :
    Measurable (Function.uncurry (sectionMass A)) := by
  let B := {p : ℝ × Field N | ray p.2 ∈ A ∧ p.1 ∈ Ioo 0 (height p.2)}
  have hb : MeasurableSet B :=
    (((continuous_ray N).comp continuous_snd).measurable ha).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_fst ((continuous_height N).measurable.comp measurable_snd)))
  exact ((measurable_fst.pow_const (N.val - 1)).ennreal_ofReal).indicator hb

theorem section_integral (A : Set (Spin N)) (y : Field N) :
    N.val * (∫⁻ r, sectionMass A r y) =
      (ray ⁻¹' A).indicator (fun z => ENNReal.ofReal (height z ^ N.val)) y := by
  by_cases h : ray y ∈ A
  · have he : (fun r => sectionMass A r y) =
        (Ioo 0 (height y)).indicator (fun r => ENNReal.ofReal (r ^ (N.val - 1))) := by
      funext r
      simp [sectionMass, slice, Set.indicator, h]
    rw [he, lintegral_indicator measurableSet_Ioo, radial_mass N (height_pos y),
      indicator_of_mem (show y ∈ ray ⁻¹' A from h)]
  simp [sectionMass, slice, Set.indicator, h]

theorem surface_apply (ha : MeasurableSet A) (hu : A ⊆ upper N) :
    (volume : Measure (SpinSpace N)).toSphere A =
      ∫⁻ y in ray ⁻¹' A, ENNReal.ofReal (height y ^ N.val) := by
  have hm := measurableSet_spinCone ha
  have he : volume (spinCone A) = ∫⁻ r, ∫⁻ y, sectionMass A r y := by
    rw [← (pack_preserving N).measure_preimage hm.nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_apply_symm ((continuous_pack N).measurable hm)]
    refine lintegral_congr fun r => ?_
    change volume {z | pack (z, r) ∈ spinCone A} = _
    rw [slice_volume hu]
    exact (lintegral_indicator_const (measurableSet_slice ha r) _).symm
  rw [Measure.toSphere_apply' _ ha]
  change (Module.finrank ℝ (SpinSpace N) : ℝ≥0∞) * volume (spinCone A) = _
  rw [show Module.finrank ℝ (SpinSpace N) = N.val by simp, he,
    lintegral_lintegral_swap (measurable_sectionMass ha).aemeasurable,
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
    ← lintegral_indicator ((continuous_ray N).measurable ha)]
  exact lintegral_congr (section_integral A)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Chart
end
