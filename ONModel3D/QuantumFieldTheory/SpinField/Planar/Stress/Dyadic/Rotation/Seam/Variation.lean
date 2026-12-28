module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Seam.Motion

/-! # Uniform displacement estimates for complex shear -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open Real QFTInfra.Foundation
open Shear (projection)
open Grid (turn)

variable {t j : Fin 3} {N D P u : ℝ} {s : ℂ}

/-- Two small angular factors are harmless compared to the real separation. -/
theorem enough_gap (hn : 2000 ≤ N) :
    2 * exp (-(2*N^6)) ≤ (N^3)⁻¹ * exp (-(N^6)) := by
  have hp : 1 ≤ N := by linarith
  have he : 2 * N^3 ≤ exp (N^6) := by
    have h := pow_le_pow_right₀ hp (by decide : 4 ≤ 6)
    linarith only [h, add_one_le_exp (N^6),
      mul_le_mul_of_nonneg_right hn (show 0 ≤ N^3 from pow_nonneg (by linarith) _),
      one_le_pow₀ (n:=3) hp]
  have hp₀ : 0 < N := by linarith only [hn]
  have hh : 2 * exp (-(N^6)) ≤ (N^3)⁻¹ := by
    rw [exp_neg, ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (exp_pos _)
      (show 0 < N^3 by positivity), one_mul]
    exact he
  rw [show -(2*N^6) = -(N^6) + -(N^6) by ring, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh (exp_pos _).le

theorem shear_size (hn : 2000 ≤ N) (hs : ‖s‖ < 4) (hu : |u| ≤ P) (hd : (N^3)⁻¹ * P ≤ D) :
    ‖(((N^4)⁻¹:ℝ):ℂ) * s * (u:ℂ)‖ ≤ D/4 := by
  have hp : 0 < N := by linarith
  have hP : 0 ≤ P := (abs_nonneg _).trans hu
  have he : (N^4)⁻¹ * 4 ≤ (N^3)⁻¹ / 4 := by
    field_simp
    linarith only [hn]
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs u,
    Real.norm_of_nonneg (by positivity : 0 ≤ (N^4)⁻¹)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hs.le (by positivity)) hu (abs_nonneg _)
    (by positivity)).trans ?_
  linarith only [hd, mul_le_mul_of_nonneg_right he hP]

theorem stable_gap (D E : ℝ) {U V : ℂ} (hd : 2 * exp (-(2*N^6)) ≤ D)
    (hu : ‖U‖ ≤ D/4) (hv : ‖V‖ ≤ D/4) :
    exp (-(2*N^6)) ≤ ((D:ℂ)+U).re ∧
      |((E:ℂ)+V).im| ≤ ((D:ℂ)+U).re / 2 := by
  rw [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
  have h₁ := (neg_le_abs U.re).trans ((Complex.abs_re_le_norm _).trans hu)
  have h₂ := (Complex.abs_im_le_norm V).trans hv
  constructor <;> linarith only [hd,h₁,h₂,exp_pos (-(2*N^6))]

theorem moved_rot_first (h : t ≠ j) (θ : ℝ) (s : ℂ) (u : Point 2) :
    turned h θ (moved t j s u) t =
      (turn (plane h θ) u t:ℂ) + (sin θ:ℂ) * (s * (u t:ℂ)) := by
  rw [turned_first, moved_first h, moved_second, turn_plane_first]
  push_cast
  ring

theorem moved_rot_second (h : t ≠ j) (θ : ℝ) (s : ℂ) (u : Point 2) :
    turned h θ (moved t j s u) j =
      (turn (plane h θ) u j:ℂ) + (cos θ:ℂ) * (s * (u t:ℂ)) := by
  rw [turned_second, moved_first h, moved_second, turn_plane_second]
  push_cast
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
