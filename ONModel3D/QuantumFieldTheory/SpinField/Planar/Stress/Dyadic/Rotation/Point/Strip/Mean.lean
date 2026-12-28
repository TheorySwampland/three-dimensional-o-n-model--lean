module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Fourier
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FunProp

/-! # Angular Fourier coefficients in the quarter-turn period -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation

open Filter Set Metric
open scoped Topology

namespace Harmonic

open MeasureTheory
open scoped ComplexConjugate ENNReal

def period : ℝ := Real.pi / 2

theorem period_one : 1 < period := by unfold period; linarith only [Real.pi_gt_three]
theorem period_two : period < 2 := by unfold period; linarith only [Real.pi_lt_four]
theorem period_pos : 0 < period := one_pos.trans period_one

/-- Normalized Lebesgue measure on a single angular period. -/
def angles : Measure ℝ :=
  (ENNReal.ofReal period)⁻¹ • volume.restrict (Ioc 0 period)

instance : IsProbabilityMeasure angles := by
  constructor
  simp only [angles, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Ioc, sub_zero, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr period_pos) ENNReal.ofReal_ne_top

theorem angles_integral (f : ℝ → ℂ) :
    ∫ x, f x ∂angles = (period : ℂ)⁻¹ * ∫ x in (0 : ℝ)..period, f x := by
  rw [angles, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal period_pos.le,
    Complex.real_smul, Complex.ofReal_inv, intervalIntegral.integral_of_le period_pos.le]

theorem integrable_angles {E : Type*} [NormedAddCommGroup E] {f : ℝ → E}
    (hf : Continuous f) : Integrable f angles :=
  (hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr period_pos))

variable {k l : ℤ} {f g : ℝ → ℂ} {A : ℝ}

def coeff (f : ℝ → ℂ) (k : ℤ) : ℂ := ∫ t, f t * wave (-k) t ∂angles

@[simp] theorem wave_zero (x : ℝ) : wave 0 x = 1 := by simp [wave]

theorem wave_neg (k : ℤ) (t : ℝ) : wave (-k) t = conj (wave k t) := by
  rw [wave, wave, ← Complex.exp_conj]
  simp [Complex.conj_ofReal, Complex.conj_I, map_ofNat]

theorem wave_continuous (k : ℤ) : Continuous (wave k) := by unfold wave; fun_prop

theorem wave_add (k l : ℤ) (t : ℝ) : wave (k+l) t = wave k t * wave l t := by
  simp only [wave, ← Complex.exp_add, Int.cast_add]
  congr 1
  ring

theorem wave_translate (k : ℤ) (x y : ℝ) :
    wave k (x-y) = wave k x * wave (-k) y := by
  simp only [wave, ← Complex.exp_add, Int.cast_neg, Complex.ofReal_sub]
  congr 1
  ring

theorem wave_period (k : ℤ) : wave k period = 1 := by
  rw [wave, period, ← Complex.exp_int_mul_two_pi_mul_I k]
  congr 1
  push_cast
  ring

theorem wave_integral (k : ℤ) :
    ∫ t, wave k t ∂angles = if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  let c : ℂ := 4 * k * Complex.I
  have hc : c ≠ 0 := by unfold c; exact mul_ne_zero (mul_ne_zero (by norm_num)
    (Int.cast_ne_zero.mpr hk)) Complex.I_ne_zero
  have he (x : ℝ) : wave k x = Complex.exp (c * x) := by
    unfold wave c
    congr 1
    ring
  have hp := wave_period k
  rw [he] at hp
  rw [angles_integral, show wave k = _ from funext he, integral_exp_mul_complex hc,
    hp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div, mul_zero,
    ite_eq_right hk]

theorem coeff_wave (k l : ℤ) : coeff (wave k) l = if k = l then 1 else 0 := by
  rw [coeff]
  simp_rw [← wave_add, ← sub_eq_add_neg]
  rw [show (fun t => wave (k-l) t) = wave (k-l) from rfl, wave_integral]
  simp only [sub_eq_zero]

theorem integrable_twist (hf : Integrable f angles) (k : ℤ) :
    Integrable (fun t => f t * wave k t) angles :=
  hf.mul_bdd (wave_continuous k).aestronglyMeasurable
    (Eventually.of_forall fun t => (wave_norm k t).le)

theorem coeff_bound (A : ℝ) (hf : ∀ t, ‖f t‖ ≤ A) (k : ℤ) :
    ‖coeff f k‖ ≤ A := by
  simpa only [coeff, mul_one, probReal_univ] using norm_integral_le_of_norm_le_const
    (f := fun t => f t * wave (-k) t) (μ := angles) (C := A)
    (Eventually.of_forall fun t => by rw [norm_mul, wave_norm, mul_one]; exact hf t)

theorem coeff_sub (hf : Integrable f angles) (hg : Integrable g angles) (k : ℤ) :
    coeff (f-g) k = coeff f k - coeff g k := by
  simp only [coeff, Pi.sub_apply, sub_mul]
  exact integral_sub (integrable_twist hf _) (integrable_twist hg _)

end Harmonic

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation
end
