module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Dose

/-! # Reduction of a private height integral to a single dose integral

The bound needs only the full unit interval for the dose. The permitted
range of the minimum for given differences can be arbitrarily short. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

variable {I : Type} [Fintype I] [DecidableEq I]
  {e : ℝ} {F : (I → ℝ) → ℝ≥0∞} {B : ℝ≥0∞}

/-- One term in the cover by the location of the minimum. -/
theorem region_le (hf : Measurable F) (he : 0 < e) (hu : e ≤ 1) (i : I)
    (hb : ∀ d ∈ cube {j : I // j ≠ i},
      (∫⁻ t in Set.Icc (0 : ℝ) 1, F (dose i e d t)) ≤ B) :
    (∫⁻ x in region i, F (e • x)) ≤ ENNReal.ofReal e⁻¹ * B := by
  let V := cube {j : I // j ≠ i}
  have hg : Measurable (fun x => F (e • x)) := hf.comp (measurable_id.const_smul e)
  have hp := ((fill_preserving i).restrict_preimage (measurable_region i)).lintegral_comp hg
  rw [← hp]
  refine (lintegral_mono_set (preimage_subset i)).trans ?_
  rw [← Measure.prod_restrict,
    lintegral_prod_symm (fun p => F (e • fill i p)) (hg.comp (fill_preserving i).measurable).aemeasurable]
  have hd : ∀ᵐ d ∂volume.restrict V, d ∈ V := ae_restrict_mem (measurable_cube _)
  have hc : (∫⁻ _ in V, ENNReal.ofReal e⁻¹ * B) = ENNReal.ofReal e⁻¹ * B := by
    rw [setLIntegral_const, volume_cube, mul_one]
  apply le_trans _ hc.le
  refine lintegral_mono_ae (hd.mono fun d hd' => ?_)
  simp only [scaled_fill]
  refine (widen (f := fun t => F (dose i e d t)) he hu (hf.comp (measurable_dose i e d))).trans ?_
  exact mul_le_mul_of_nonneg_left (hb d hd') (by positivity)

/-- Independent uniform heights, with amplitude e, pay a single factor
card(I)/e even when there are many private coordinates in one shell. -/
theorem uniform_le [Nonempty I] (hf : Measurable F) (he : 0 < e) (hu : e ≤ 1)
    (hb : ∀ i : I, ∀ d ∈ cube {j : I // j ≠ i},
      (∫⁻ t in Set.Icc (0 : ℝ) 1, F (dose i e d t)) ≤ B) :
    (∫⁻ x : I → unitInterval, F (fun i => e * (x i).val)) ≤
      Fintype.card I * (ENNReal.ofReal e⁻¹ * B) := by
  have hg : Measurable (fun x : I → ℝ => F (e • x)) := hf.comp (measurable_id.const_smul e)
  have ht := (preserving_cube I).lintegral_comp hg
  refine ht.le.trans ?_
  rw [cover]
  refine (lintegral_iUnion_le region _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun i _ => region_le hf he hu i (hb i))).trans_eq ?_
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
