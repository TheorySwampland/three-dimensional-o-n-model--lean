module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Join

/-! In dimension two the squared radius has constant density one half
for the radial measure occurring in polar coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge

open MeasureTheory Set
open scoped ENNReal

def squaredRadius (r : Ioi (0 : ℝ)) : ℝ := r.val ^ 2

theorem measurable_squaredRadius : Measurable squaredRadius :=
  (continuous_subtypeVal.pow 2).measurable

theorem map_squaredRadius_Iio (x : ℝ) :
    (Measure.volumeIoiPow 1).map squaredRadius (Iio x) = ENNReal.ofReal x / 2 := by
  rw [Measure.map_apply measurable_squaredRadius measurableSet_Iio]
  by_cases hx : 0 < x
  · let r : Ioi (0 : ℝ) := ⟨Real.sqrt x,Real.sqrt_pos.mpr hx⟩
    have he : squaredRadius ⁻¹' Iio x = Iio r := by
      ext y
      exact (Real.lt_sqrt (le_of_lt y.property)).symm
    rw [he,Measure.volumeIoiPow_apply_Iio]
    change ENNReal.ofReal ((Real.sqrt x)^2 / ((↑(1 : ℕ) : ℝ)+1)) = _
    rw [Real.sq_sqrt hx.le,Nat.cast_one,one_add_one_eq_two,
      ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat]
  · have he : squaredRadius ⁻¹' Iio x = ∅ := by
      ext y
      exact iff_false_intro (not_lt.mpr ((not_lt.mp hx).trans (sq_nonneg y.val)))
    rw [he,measure_empty,ENNReal.ofReal_of_nonpos (not_lt.mp hx),ENNReal.zero_div]

theorem map_squaredRadius :
    (Measure.volumeIoiPow 1).map squaredRadius =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
  let span : ((Measure.volumeIoiPow 1).map squaredRadius).FiniteSpanningSetsIn (range Iio) :=
    { set := fun n => Iio (n : ℝ)
      set_mem := fun n => mem_range_self _
      finite := fun n => by rw [map_squaredRadius_Iio]; finiteness
      spanning := iUnion_eq_univ_iff.mpr (fun x => exists_nat_gt x) }
  refine Measure.FiniteSpanningSetsIn.ext
    (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iio _)) isPiSystem_Iio span ?_
  rintro _ ⟨x,rfl⟩
  rw [map_squaredRadius_Iio,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iio,
    inter_comm,Ioi_inter_Iio,Real.volume_Ioo,sub_zero,div_eq_mul_inv,mul_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge
end
