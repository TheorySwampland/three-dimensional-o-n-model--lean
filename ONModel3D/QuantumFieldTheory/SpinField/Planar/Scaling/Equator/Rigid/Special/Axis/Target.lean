module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Quiet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Poisson.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Identification of the logarithmic Laplace trial with the magnetic
two-point function in its probe normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis

open Critical Collision NonGaussian MeasureTheory Set Real
open Poisson (target)

variable {ν : State} {S : LatticeFamily} {p : RealTest} {Q : FieldLaw 2} {q : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p)

include hν hS hp hQ

theorem capped (hy : 0 < line Q 1)
    (hu : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) :
    axialSpectrum Q ≤ ENNReal.ofReal (exp 1 * line Q 1) • Spectral.weight q := by
  refine (cap hν hS hp hQ hu).trans ?_
  rw [Spectral.weight,← withDensity_smul _ (Spectral.measurable_power q)]
  apply withDensity_mono
  filter_upwards with x
  rw [Pi.smul_apply,smul_eq_mul,ENNReal.ofReal_mul (by positivity)]

theorem target_line (q s : ℝ) :
    target q (1/2) (axialSpectrum Q) s = exp (q*s) * line Q (exp s) := by
  rw [target,show (2:ℝ)*(1/2)=1 by norm_num,one_mul,
    ← (physical hν hS hp hQ).reads _ (exp_pos s)]
  rfl

theorem target_zero (q : ℝ) : target q (1/2) (axialSpectrum Q) 0 = line Q 1 := by
  simp only [target_line hν hS hp hQ,mul_zero,exp_zero,one_mul]

theorem target_major (hu : ∀ r > (0:ℝ), line Q r ≤ line Q 1 * r ^ (-q)) (s : ℝ) :
    target q (1/2) (axialSpectrum Q) s ≤ target q (1/2) (axialSpectrum Q) 0 := by
  rw [target_zero hν hS hp hQ,target_line hν hS hp hQ]
  refine (mul_le_mul_of_nonneg_left (hu _ (exp_pos _)) (exp_pos _).le).trans_eq ?_
  rw [mul_left_comm,← exp_mul,mul_neg,mul_comm s q,exp_neg,mul_inv_cancel₀ (exp_pos _).ne',
    mul_one]

theorem line_power (ht : ∀ s, target q (1/2) (axialSpectrum Q) s =
    target q (1/2) (axialSpectrum Q) 0) (r : ℝ) (hr : 0 < r) :
    line Q r = line Q 1 * r ^ (-q) := by
  have hh := ht (log r)
  rw [target_zero hν hS hp hQ,target_line hν hS hp hQ,exp_log hr,
    mul_comm q _,exp_mul,exp_log hr] at hh
  rw [← hh,rpow_neg hr.le,mul_comm (r^q),mul_assoc,
    mul_inv_cancel₀ (rpow_pos_of_pos hr _).ne',mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis
