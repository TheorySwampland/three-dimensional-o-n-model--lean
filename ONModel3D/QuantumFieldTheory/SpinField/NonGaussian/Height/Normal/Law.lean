module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal.Rotation

/-! Use the normalized Lebesgue restriction to the coefficient cube.
Clamping outside the cube only makes the map total, it does not alter
a coefficient in the support of the measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal

open MeasureTheory Set Metric Wave ProbabilityTheory
open scoped ENNReal

def clip (t : ℝ) : Entry :=
  ⟨max (-1) (min 1 t),le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def coeff (q : Pair) : Coeff := fun i j => (clip (q.1 i j),clip (q.2 i j))

theorem continuous_coeff : Continuous coeff := by
  have hc : Continuous clip := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _
  exact continuous_pi fun i => continuous_pi fun j =>
    (hc.comp (by fun_prop : Continuous (fun q : Pair => q.1 i j))).prodMk
      (hc.comp (by fun_prop : Continuous (fun q : Pair => q.2 i j)))

theorem clip_eq {t : ℝ} (h : |t| ≤ 1) : (clip t).val = t := by
  change max (-1) (min 1 t) = t
  rw [min_eq_right (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]

theorem coeff_value {q : Pair} (hq : q ∈ cube) (x : Space) (i j : Fin 3) :
    term (coeff q i j) (x j) = (rotate x q).1 i j := by
  rw [term,coeff,clip_eq (small_entry hq.1 i j),clip_eq (small_entry hq.2 i j)]
  rfl

theorem coeff_slopes {q : Pair} (hq : q ∈ cube) (x : Space) :
    slopes (coeff q) x = (rotate x q).2 := by
  ext i j
  rw [slopes,Wave.slope,coeff,clip_eq (small_entry hq.1 i j),clip_eq (small_entry hq.2 i j)]
  rfl

theorem measurableSet_cube : MeasurableSet cube :=
  measurableSet_closedBall.prod measurableSet_closedBall

theorem raw_cube_pos : 0 < raw cube := by
  rw [raw,cube,Measure.prod_prod]
  exact ENNReal.mul_pos (measure_closedBall_pos rows 0 one_pos).ne'
    (measure_closedBall_pos rows 0 one_pos).ne'

theorem raw_cube_finite : raw cube ≠ ∞ := by
  rw [raw,cube,Measure.prod_prod]
  exact ENNReal.mul_ne_top measure_closedBall_lt_top.ne measure_closedBall_lt_top.ne

def law : Measure Coeff := (cond raw cube).map coeff

instance lawProbability : IsProbabilityMeasure law := by
  have : IsProbabilityMeasure (cond raw cube) :=
    cond_isProbabilityMeasure_of_finite raw_cube_pos.ne' raw_cube_finite
  exact (Measure.isProbabilityMeasure_map_iff continuous_coeff.measurable.aemeasurable).mpr this

theorem law_apply {S : Set Coeff} (h : MeasurableSet S) :
    law S = (raw cube)⁻¹ * raw (cube ∩ coeff ⁻¹' S) := by
  rw [law,Measure.map_apply continuous_coeff.measurable h,cond_apply measurableSet_cube]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Normal
end
