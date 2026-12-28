module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Strip.Contour

/-!
# A Fourier character normalized at the destination height

Moving from a smaller to a larger signed frequency times height keeps
the comparison on the entire contour contractive.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open Complex (I)
open Real (exp)
open MeasureTheory

def character (k : ℤ) (b : ℝ) (z : ℂ) :=
  Complex.exp (-(4 * (k : ℂ) * z) * I - 4 * k * b)

theorem character_holo (k : ℤ) (b : ℝ) : Differentiable ℂ (character k b) := by
  unfold character
  fun_prop

theorem character_apply (k : ℤ) (b x a : ℝ) :
    character k b (coord x a) = wave (-k) x * exp (4 * (k : ℝ) * (a-b)) := by
  rw [character, coord, wave, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  linear_combination -(4 : ℂ) * k * a * Complex.I_sq

theorem character_bound {k : ℤ} {a b : ℝ} (h : (k : ℝ)*a ≤ k*b)
    (x : ℝ) (u : ℝ) (hu : u ∈ uIcc a b) : ‖character k b (coord x u)‖ ≤ 1 := by
  rw [character_apply, norm_mul, wave_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have hm : (k : ℝ) * u ≤ k*b := by
    rcases mem_uIcc.mp hu with hu | hu <;> rcases le_total 0 (k : ℝ) with hk | hk
    · exact mul_le_mul_of_nonneg_left hu.2 hk
    · exact (mul_le_mul_of_nonpos_left hu.1 hk).trans h
    · exact (mul_le_mul_of_nonneg_left hu.2 hk).trans h
    · exact mul_le_mul_of_nonpos_left hu.1 hk
  linarith only [hm]

theorem character_seam (k : ℤ) (b u : ℝ) :
    character k b (coord period u) = character k b (coord 0 u) := by
  rw [character_apply, character_apply, wave_period]
  simp [wave]

theorem character_integral (F : ℂ → ℂ) (k : ℤ) (a b : ℝ) :
    (∫ x in (0 : ℝ)..period, row (F * character k b) a x) =
      exp (4 * (k : ℝ) * (a-b)) * ((period : ℂ) * coeff (row F a) k) := by
  rw [coeff, angles_integral, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr period_pos.ne'),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ => ?_
  simp only [row, Pi.mul_apply, character_apply]
  ring

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
