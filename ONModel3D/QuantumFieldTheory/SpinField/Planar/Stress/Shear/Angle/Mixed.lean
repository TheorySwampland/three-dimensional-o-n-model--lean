module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Twist
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Module

/-! The mixed angular derivative is determined by the two axial
accelerations and a curvature correction. Only position derivatives
of the original vectors are used. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : Point 2 → E} {f : ℝ → E}

private theorem norm_second (hf : ContDiff ℝ ∞ f) :
    deriv (deriv (fun t => ‖f t‖ ^ 2)) 0 =
      2 * (⟪deriv (deriv f) 0, f 0⟫ + ‖deriv f 0‖ ^ 2) := by
  have h (t : ℝ) := (hf.differentiable (by simp) t).hasDerivAt
  have h₁ : deriv (fun t => ‖f t‖ ^ 2) = fun t => 2 * ⟪deriv f t, f t⟫ := by
    funext t
    simp only [← real_inner_self_eq_norm_sq]
    rw [((h t).inner ℝ (h t)).deriv, real_inner_comm (f t), two_mul]
  have h₂ := ((contDiff_infty_iff_deriv.mp hf).2.differentiable (by simp) 0).hasDerivAt
  rw [h₁, ((h₂.inner ℝ (h 0)).const_mul 2).deriv, real_inner_self_eq_norm_sq, add_comm]

private theorem cos_second (c : ℝ) :
    deriv (deriv (fun t => cos t ^ 2 * c)) 0 = -2 * c := by
  have h : deriv (fun t => cos t ^ 2 * c) =
      fun t => (2 * cos t * -sin t) * c := by
    funext t
    simp
  rw [h]
  have hd := ((((hasDerivAt_cos 0).const_mul 2).mul (hasDerivAt_sin 0).neg).mul_const c).deriv
  simp only [Pi.mul_apply, Pi.neg_apply, sin_zero, cos_zero, neg_zero, mul_zero,
    zero_add, mul_one, mul_neg] at hd
  simpa only [neg_mul, mul_neg] using hd

theorem mixed_sq (hf : Regular F) (hi : Isotropic F) (hs : Skew F) :
    ‖hess F (e 0) (e 1) (e 2)‖ ^ 2 =
      ⟪second F (e 0) (e 1), second F (e 0) (e 2)⟫ - ‖first F (e 0) (e 2)‖ ^ 2 := by
  have ha := pair_e (show (0 : Fin 3) ≠ 1 by decide)
  have he := norm_second ((hf.twist 2 0).smooth ha)
  rw [funext (cross_norm hf hi), cos_second] at he
  change _ = 2 * (⟪second (twist 2 0 F) (e 0) (e 1),
    (twist 2 0 F ∘ arc (e 0) (e 1)) 0⟫ + ‖first (twist 2 0 F) (e 0) (e 1)‖ ^ 2) at he
  rw [Function.comp_apply, arc_zero, normal_twist hf, cross_second hf hs, cross_first hf] at he
  linarith only [he]

private def diagonal (d : ℝ) : Point 2 :=
  (√2)⁻¹ • (e 1 + d • e 2)

private theorem half : (√2)⁻¹ * (√2)⁻¹ = 1 / 2 := by
  rw [← sq, inv_pow, sq_sqrt (by norm_num), one_div]

private theorem diagonal_plane {d : ℝ} (hd : d * d = 1) :
    Ortho (e 0) (diagonal d) := by
  refine ⟨radius_e _, ?_, ?_⟩
  · apply (sq_eq_sq₀ (show 0 ≤ radius _ from sqrt_nonneg _) zero_le_one).mp
    rw [radius_sq, diagonal, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, half]
    simp [e, axis,
      dotProduct, Fin.sum_univ_three]
    linarith
  · rw [e_dot]
    simp [diagonal, e, axis]

private theorem second_diagonal (hf : Regular F) {d : ℝ} (hd : d * d = 1) :
    second F (e 0) (diagonal d) =
      (1 / 2 : ℝ) • (second F (e 0) (e 1) + second F (e 0) (e 2)) +
        d • hess F (e 0) (e 1) (e 2) := by
  rw [hf.second_eq (diagonal_plane hd), hf.second_eq (pair_e (by decide : (0 : Fin 3) ≠ 1)),
    hf.second_eq (pair_e (by decide : (0 : Fin 3) ≠ 2))]
  simp only [diagonal, map_smul, map_add, _root_.smul_apply, _root_.add_apply, hf.hess_symm (radius_e 0) (e 2) (e 1)]
  rw [smul_comm d (√2)⁻¹, ← smul_add, smul_smul, half, smul_add d, smul_smul, hd]
  module

/-- Trace of the two axial accelerations, with a minus sign. -/
def trace (F : Point 2 → E) : E :=
  -(second F (e 0) (e 1) + second F (e 0) (e 2))

/-- The excess of the accelerative square over its pure second mode. -/
def deficit (F : Point 2 → E) : ℝ :=
  ‖second F (e 0) (e 1)‖ ^ 2 - 4 * ‖first F (e 0) (e 1)‖ ^ 2

theorem deficit_nonneg (hf : Regular F) (hi : Isotropic F) (hp : Antipodal F) :
    0 ≤ deficit F := by
  have hh := first_second hf hi hp (pair_e (show (0 : Fin 3) ≠ 1 by decide))
  unfold deficit
  linarith only [pow_le_pow_left₀ (by positivity) hh 2]

theorem trace_norm (hf : Regular F) (hi : Isotropic F) (hs : Skew F) :
    ‖trace F‖ ^ 2 =
      12 * ‖first F (e 0) (e 1)‖ ^ 2 + 8 / 3 * deficit F := by
  have ha := pair_e (show (0 : Fin 3) ≠ 1 by decide)
  have hb := pair_e (show (0 : Fin 3) ≠ 2 by decide)
  have h₁ := hi.second_sq hf (diagonal_plane (show (1 : ℝ) * 1 = 1 by norm_num)) ha
  have h₂ := hi.second_sq hf (diagonal_plane (show (-1 : ℝ) * -1 = 1 by norm_num)) ha
  rw [second_diagonal hf (by norm_num), one_smul, norm_add_sq_real] at h₁
  rw [second_diagonal hf (by norm_num), neg_one_smul, ← sub_eq_add_neg, norm_sub_sq_real] at h₂
  simp only [norm_smul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num),
    mul_pow, norm_add_sq_real] at h₁ h₂
  rw [trace, norm_neg, norm_add_sq_real, deficit]
  linarith only [h₁, h₂, hi.second_sq hf hb ha, hi.first_sq hf hb ha, mixed_sq hf hi hs]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
