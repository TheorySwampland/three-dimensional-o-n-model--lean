module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Projection.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

/-! A near minimizer has small residual against every test in
the operator unit ball. The allowed error in the squared distance
is the inverse squared radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection

open scoped RealInnerProductSpace

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {x y z : H} {r R : ℝ} {T : E →ₗ[ℝ] H} {v w t : E}

theorem distance (hr : 0 < r) (hr' : r ≤ 1) (hx : ‖x‖ ≤ 2) (hy : ‖y‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (h : ‖x‖^2 ≤ ‖x-(r • y - (r^2) • z)‖^2 + r^2) : ⟪y,x⟫ ≤ 5*r := by
  let d := r • y - (r^2) • z
  have hd : ‖d‖ ≤ 2*r := by
    refine (norm_sub_le ..).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hr.le,Real.norm_of_nonneg (sq_nonneg _)]
    linarith only [mul_le_of_le_one_right hr.le hy,mul_le_of_le_one_right (sq_nonneg r) hz,
      mul_le_of_le_one_right hr.le hr']
  have hh := (real_inner_le_norm x z).trans
    (mul_le_mul hx hz (norm_nonneg _) (by norm_num))
  rw [norm_sub_sq_real,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at h
  rw [real_inner_comm]
  apply (mul_le_mul_iff_right₀ hr).mp
  linarith only [h,mul_le_mul_of_nonneg_left hh (sq_nonneg r),
    show ‖r • y - (r^2) • z‖^2 ≤ (2*r)^2 from pow_le_pow_left₀ (norm_nonneg _) hd 2,
    sq_nonneg r]

theorem admissible (hR : 1 ≤ R) (hw : ‖w‖ ≤ R) (ht : ‖t‖ ≤ 1) :
    ‖(1-(R⁻¹)^2) • w + R⁻¹ • t‖ ≤ R := by
  have hp := zero_lt_one.trans_le hR
  have hh := inv_le_one_of_one_le₀ hR
  have hu := sub_nonneg.mpr (pow_le_one₀ (inv_nonneg.mpr hp.le) hh (n := 2))
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hu,Real.norm_of_nonneg (inv_nonneg.mpr hp.le)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hw hu)
    (mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr hp.le))).trans_eq ?_
  rw [sub_mul,one_mul,sq,mul_assoc,inv_mul_cancel₀ hp.ne',sub_add_cancel]

theorem residual (ht : ∀ u, ‖T u‖ ≤ ‖u‖) (hv : ‖T v‖ ≤ 1) (hR : 1 ≤ R) :
    ∃ w : E, ‖w‖ ≤ R ∧ ‖T w‖ ≤ 1 ∧
      ∀ z : E, ‖z‖ ≤ 1 → ⟪T z,T (v-w)⟫ ≤ 5*R⁻¹ := by
  have hp := zero_lt_one.trans_le hR
  obtain ⟨w,hw,h₁,h₂⟩ := choose hv hp.le (sq_pos_of_pos (inv_pos.mpr hp))
  refine ⟨w,hw,h₁,fun z hz => ?_⟩
  have hx : ‖T v - T w‖ ≤ 2 :=
    (norm_sub_le ..).trans (by linarith only [hv,h₁])
  rw [map_sub]
  refine distance (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hR) hx ((ht z).trans hz) h₁ ?_
  have hi := h₂ _ (admissible hR hw hz)
  rw [map_add,map_smul,map_smul] at hi
  rw [show T v - T w - (R⁻¹ • T z - (R⁻¹)^2 • T w) =
      T v - ((1-(R⁻¹)^2) • T w + R⁻¹ • T z) by module]
  exact hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Projection
