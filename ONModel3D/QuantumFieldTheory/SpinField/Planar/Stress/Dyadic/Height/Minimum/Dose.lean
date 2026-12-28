module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Minimum.Cube

/-! # A common dose after choosing one minimum

Only the absolute minimum is rescaled and integrated up to one.
The remaining coordinates are normalized differences in a unit cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum

open MeasureTheory
open scoped ENNReal

theorem widen {e : ℝ} (he : 0 < e) (hu : e ≤ 1)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ u in Set.Icc (0 : ℝ) 1, f (e * u)) ≤
      ENNReal.ofReal e⁻¹ * ∫⁻ u in Set.Icc (0 : ℝ) 1, f u := by
  let U := Set.Icc (0 : ℝ) 1
  have hs : U ⊆ (e * ·) ⁻¹' U := fun u h =>
    ⟨mul_nonneg he.le h.1, (mul_le_mul_of_nonneg_left h.2 he.le).trans
      ((mul_one _).le.trans hu)⟩
  have hp : MeasurePreserving (e * ·) volume (ENNReal.ofReal e⁻¹ • volume) := by
    refine ⟨measurable_const.mul measurable_id,?_⟩
    rw [Real.map_volume_mul_left he.ne', abs_of_pos (inv_pos.mpr he)]
  apply (lintegral_mono_set (f := fun u => f (e * u)) hs).trans
  rw [(hp.restrict_preimage (show MeasurableSet U from measurableSet_Icc)).lintegral_comp hf,
    Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The pivot height is t and each other height is t plus its private
difference. This formula applies on the enlarged region as well. -/
def dose (i : I) (e : ℝ) (d : Rest i) (t : ℝ) : I → ℝ :=
  fill i (t, e • d)

theorem dose_at (i : I) (e : ℝ) (d : Rest i) (t : ℝ) :
    dose i e d t i = t :=
  fill_at i _

theorem dose_other (i : I) (e : ℝ) (d : Rest i) (t : ℝ) {j : I} (h : j ≠ i) :
    dose i e d t j = e * d ⟨j,h⟩ + t :=
  fill_other i _ h

theorem scaled_fill (i : I) (e : ℝ) (d : Rest i) (t : ℝ) :
    e • fill i (t,d) = dose i e d (e * t) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [Pi.smul_apply, smul_eq_mul, fill_at, dose_at]
  simp only [Pi.smul_apply, smul_eq_mul, fill_other _ _ hj, dose_other _ _ _ _ hj, mul_add]

theorem measurable_dose (i : I) (e : ℝ) (d : Rest i) :
    Measurable (dose i e d) :=
  (fill_preserving i).measurable.comp (measurable_id.prodMk measurable_const)

theorem dose_mem (i : I) {e : ℝ} (he : 0 ≤ e) {d : Rest i}
    (hd : d ∈ cube {j : I // j ≠ i}) (t : ℝ) (j : I) :
    dose i e d t j ∈ Set.Icc t (t+e) := by
  by_cases hj : j = i
  · rw [hj,dose_at]
    exact ⟨le_rfl, le_add_of_nonneg_right he⟩
  rw [dose_other i _ _ _ hj]
  have h := mem_cube.mp hd ⟨j,hj⟩
  exact ⟨le_add_of_nonneg_left (mul_nonneg he h.1),by linarith [mul_le_mul_of_nonneg_left h.2 he]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Minimum
end
