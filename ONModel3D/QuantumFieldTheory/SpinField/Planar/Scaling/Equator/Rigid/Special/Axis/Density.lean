module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Support
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Ceiling
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The magnetic axis spectrum is Lebesgue measure weighted by
the mass below the specified energy. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Set MeasureTheory Filter Real
open scoped ENNReal

theorem density (m : Measure ℝ) [SFinite m] :
    shell m = volume.withDensity (fun y => m (Iio y)) := by
  ext s hs
  let W := {z : ℝ × ℝ | z.2 ∈ s ∧ z.1 < z.2}
  have hw : MeasurableSet W :=
    (measurable_snd hs).inter (measurableSet_lt measurable_fst measurable_snd)
  trans (m.prod volume) W
  · have ha : Measurable (fun z : ℝ × ℝ => z.1 + z.2) := by fun_prop
    rw [shell,Measure.map_apply ha hs,Measure.prod_apply (ha hs),Measure.prod_apply hw]
    refine lintegral_congr fun x => ?_
    change volume.restrict (Ioi (0:ℝ)) ((fun y => x + y) ⁻¹' s) = volume (s ∩ Ioi x)
    exact ((Rigid.forward x).measure_preimage hs.nullMeasurableSet).trans
      (Measure.restrict_apply hs)
  rw [Measure.prod_apply_symm hw,withDensity_apply _ hs,← lintegral_indicator hs]
  refine lintegral_congr fun y => ?_
  by_cases hy : y ∈ s
  · rw [indicator_of_mem hy]
    congr 1
    ext x
    simp [W,hy]
  rw [indicator_of_notMem hy]
  simp [W,hy]

theorem mass_below {m : Measure ℝ} {y : ℝ} (hy : 0 < y)
    (hi : Integrable (fun x => exp (-(y⁻¹*x))) m) :
    m (Iio y) ≤ ENNReal.ofReal (exp 1 * laplace m y⁻¹) := by
  have he : (∫⁻ x, (Iio y).indicator (fun _ => (1:ℝ≥0∞)) x ∂m) = m (Iio y) := by
    rw [lintegral_indicator measurableSet_Iio]
    simp
  rw [← he,laplace,← integral_const_mul,ofReal_integral_eq_lintegral_ofReal
    (hi.const_mul _) (.of_forall fun _ => by positivity)]
  refine lintegral_mono fun x => ?_
  by_cases hx : x ∈ Iio y
  · rw [indicator_of_mem hx,← exp_add,← ENNReal.ofReal_one,ENNReal.ofReal_le_ofReal_iff
      (exp_pos _).le,one_le_exp_iff]
    have hh := (inv_mul_lt_iff₀ hy).mpr (show x < y * 1 by simpa using hx)
    linarith only [hh]
  rw [indicator_of_notMem hx]
  exact bot_le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
