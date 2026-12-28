module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Band
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Radial norms in units of the initial sphere. The spectral measure
is unweighted here. Two-sided fourth-order growth supplies the centered
moment estimate, and forward propagation contracts every mirror norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall

open Real Set MeasureTheory

structure Radial (ν : ℝ) where
  μ : Measure ℝ
  size : ℝ → ℝ
  finite : IsFiniteMeasure μ
  nonneg : ∀ t, 0 ≤ size t
  integrable : ∀ t : ℝ, Integrable (fun D => exp (-(2 * t) * D)) μ
  spectral : ∀ t : ℝ, (∫ D, exp (-(2 * t) * D) ∂μ) = size t ^ 2
  cap : ∃ A : ℝ, ∀ t : ℝ, size t ≤ A * exp (-(4 * t) + ν * |t|)

namespace Radial

variable {ν : ℝ}

theorem growth (S : Radial ν) : Growth S.μ ν := by
  obtain ⟨A, hA⟩ := S.cap
  refine ⟨A ^ 2, fun t => ?_⟩
  have he : (fun D => exp (t * (4 - D))) =
      (fun D => exp (4 * t) * exp (-(2 * (t / 2)) * D)) := by
    funext D
    rw [← exp_add]
    congr 1
    ring
  rw [he]
  refine ⟨(S.integrable (t / 2)).const_mul _, ?_⟩
  rw [integral_const_mul, S.spectral]
  refine (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (S.nonneg _) (hA (t / 2)) 2) (exp_pos _).le).trans_eq ?_
  rw [mul_pow, mul_left_comm, sq (exp _), ← exp_add, ← exp_add, abs_div, abs_of_pos (show (0 : ℝ) < 2 from two_pos)]
  congr 2
  ring

theorem initial (S : Radial ν) : S.μ.real univ = S.size 0 ^ 2 := by
  simpa only [mul_zero, neg_zero, zero_mul, exp_zero, integral_const,
    smul_eq_mul, mul_one] using S.spectral 0

/-- No multiplicity or purity condition is used to estimate the
intermediate mirrors. -/
theorem contract (S : Radial ν) (hν : ν ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    S.size t ≤ S.size 0 := by
  let := S.finite
  apply le_of_sq_le_sq _ (S.nonneg 0)
  rw [← S.spectral, ← S.spectral]
  apply integral_mono_ae (S.integrable _) (S.integrable _)
  filter_upwards [S.growth.support] with D hD
  have hp : 0 ≤ D := by linarith only [(abs_le.mp hD).2, hν]
  simp only [exp_le_exp, mul_zero, neg_zero, zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg two_pos.le ht)) hp

theorem shifted (S : Radial ν) (d u : ℝ) :
    propagated S.μ d u = (exp (4 * u) * S.size (u + d)) ^ 2 := by
  have he (D : ℝ) : exp (u * (4 - D) - d * D) ^ 2 =
      exp (4 * u) ^ 2 * exp (-(2 * (u + d)) * D) := by
    rw [sq, sq, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  unfold propagated
  simp_rw [he]
  rw [integral_const_mul, S.spectral, mul_pow]

/-- When the rates tend to zero the limiting norm is exactly
homogeneous of order four at all positive radii. -/
theorem exact_four (S : Radial 0) (t : ℝ) : S.size t = exp (-(4 * t)) * S.size 0 := by
  let := S.finite
  have hh : S.size t ^ 2 = (exp (-(4 * t)) * S.size 0) ^ 2 := by
    rw [← S.spectral, mul_pow, ← S.initial, mul_comm (exp _ ^ 2), ← smul_eq_mul (S.μ.real univ), ← integral_const]
    apply integral_congr_ae
    filter_upwards [S.growth.support] with D hD
    have hd := sub_eq_zero.mp (abs_nonpos_iff.mp hD)
    rw [← hd, sq, ← exp_add]
    congr 1
    ring
  exact (sq_eq_sq₀ (S.nonneg _) (mul_nonneg (exp_pos _).le (S.nonneg _))).mp hh

end Radial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall
