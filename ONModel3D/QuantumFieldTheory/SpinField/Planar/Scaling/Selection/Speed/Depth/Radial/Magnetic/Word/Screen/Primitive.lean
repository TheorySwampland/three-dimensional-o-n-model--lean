module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Weight

/-! Write the true exterior density as a tilt without changing its support. The logarithm is the primitive of its formal logarithmic derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen

open Finset PowerSeries WordJet
open scoped Classical

variable {f g : Direction} {k n : ℕ}

def primitive (g : Direction) : Direction :=
  PowerSeries.mk fun n => match n with
    | 0 => 0
    | m+1 => coeff m g / (m+1:ℝ)

theorem primitive_zero (g : Direction) : constantCoeff (primitive g) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,primitive,coeff_mk]

theorem primitive_derivative (g : Direction) : derivative (primitive g) = g := by
  ext n
  rw [coeff_derivative,primitive,coeff_mk]
  exact div_mul_cancel₀ _ (by positivity)

def logarithm (f : Direction) := primitive (f⁻¹ * derivative f)

theorem log_zero (f : Direction) : constantCoeff (logarithm f) = 0 :=
  primitive_zero _

theorem tilt_log (h : constantCoeff f = 1) : Shield.tilt (logarithm f) = f := by
  refine Shield.tilt_unique (log_zero f) h ?_
  have hn := h.trans_ne one_ne_zero
  rw [logarithm,primitive_derivative,← mul_assoc,mul_comm f,PowerSeries.inv_mul_cancel _ hn,one_mul]

theorem norm_sum (f : Direction) (k : ℕ) :
    testNorm k 1 f = ∑ i ∈ range (k+1), |coeff i f| := by
  simp [testNorm,radius_eq]

theorem norm_increase (h : k ≤ n) (f : Direction) : testNorm k 1 f ≤ testNorm n 1 f := by
  rw [norm_sum,norm_sum]
  exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => abs_nonneg _

theorem primitive_bound (f : Direction) (k : ℕ) :
    testNorm k 1 (primitive f) ≤ testNorm k 1 f := by
  rw [norm_sum,norm_sum,sum_range_succ']
  rw [coeff_zero_eq_constantCoeff_apply,primitive_zero,abs_zero,add_zero]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_succ k)) fun _ _ _ => abs_nonneg _)
  intro i _
  rw [primitive,coeff_mk]
  change |coeff i f / (i+1:ℝ)| ≤ _
  rw [abs_div,abs_of_pos (by positivity : (0:ℝ) < i+1)]
  exact div_le_self (abs_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Screen
end
