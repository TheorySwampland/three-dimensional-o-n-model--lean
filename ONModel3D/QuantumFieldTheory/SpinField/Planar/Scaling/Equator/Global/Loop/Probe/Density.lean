module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Fiber

/-! The pushforward of the smooth latitude weight has a bounded
density with respect to length. This permits using the physical
estimates that are averaged over radius labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe

open Filter MeasureTheory Set Real
open scoped Topology
open Ratio (radius)
open scoped ENNReal

variable {A : Set ℝ} {η : ℝ × ℝ → ℝ}

theorem patch_volume (hA : MeasurableSet A) :
    volume (patch ∩ radius ⁻¹' A) ≤ volume A := by
  have hh : MeasurableSet horizontal := measurableSet_Ioo
  have hm : MeasurableSet (patch ∩ radius ⁻¹' A) :=
    (hh.prod measurableSet_Ioo).inter (radius_measurable hA)
  rw [Measure.volume_eq_prod,Measure.prod_apply hm]
  refine le_trans (b := ∫⁻ x, horizontal.indicator (fun _ => volume A) x) ?_ ?_
  · apply lintegral_mono
    intro x
    by_cases hx : x ∈ horizontal
    · rw [indicator_of_mem hx]
      exact fiber hx (hm.preimage measurable_prodMk_left) (fun _ hy => hy.1.2) (fun _ hy => hy.2)
    have he : Prod.mk x ⁻¹' (patch ∩ radius ⁻¹' A) = ∅ :=
      eq_empty_of_forall_notMem fun _ hy => hx hy.1.1
    simp only [indicator_of_notMem hx,he,measure_empty,le_refl]
  rw [lintegral_indicator hh,setLIntegral_const,horizontal,Real.volume_Ioo]
  exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.mpr (by linarith))

theorem dominated (hw : Weight η) (hn : 0 ≤ η) (hp : tsupport η ⊆ patch) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ (distribution hw hn).toMeasure ≤ C • (volume : Measure ℝ) := by
  obtain ⟨B,hB⟩ := hw.compact.exists_bound_of_continuousOn hw.smooth.continuous.continuousOn
  refine ⟨ENNReal.ofReal B,ENNReal.ofReal_ne_top,Measure.le_iff.mpr fun A hA => ?_⟩
  rw [distribution,ProbabilityMeasure.toMeasure_map,Measure.map_apply radius_measurable hA,
    smul_apply,smul_eq_mul]
  change volume.withDensity (fun z => ENNReal.ofReal (η z)) (radius ⁻¹' A) ≤ _
  rw [withDensity_apply _ (radius_measurable hA)]
  have hm := (isClosed_tsupport η).measurableSet
  calc
    _ ≤ ∫⁻ z in radius ⁻¹' A, (tsupport η).indicator (fun _ => ENNReal.ofReal B) z := by
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ tsupport η
      · rw [indicator_of_mem hz]
        exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (by
          simpa only [Real.norm_eq_abs] using hB z hz))
      rw [indicator_of_notMem hz,image_eq_zero_of_notMem_tsupport hz,ENNReal.ofReal_zero]
    _ = ENNReal.ofReal B * volume (tsupport η ∩ radius ⁻¹' A) := by
      rw [lintegral_indicator hm,Measure.restrict_restrict hm,setLIntegral_const]
    _ ≤ ENNReal.ofReal B * volume A := by
      gcongr
      exact (measure_mono (inter_subset_inter hp (Subset.refl _))).trans (patch_volume hA)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Probe
end
