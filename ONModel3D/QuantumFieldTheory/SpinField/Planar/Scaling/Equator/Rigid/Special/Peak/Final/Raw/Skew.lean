module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Recenter
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Tube
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The centered chart stays uniformly away from its pole over the
whole sensor. The bounds do not depend on the magnitude of its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

variable {t s u : ℝ} {x y q z : Point 2}

theorem skew_bound (q : Point 2) (hu : u ∈ Icc (0:ℝ) 1) {h : ℝ} (hh : 0 ≤ h) :
    ‖skew q u h‖ ≤ h := by
  have hs := sq_nonneg (radius q - 2)
  have hi : radius q ≤ 1+quadratic q := by unfold quadratic; linarith only [hs]
  have huq := mul_le_mul_of_nonneg_left ((Collision.norm_le_radius q).trans hi) hu.1
  rw [skew,norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (mul_nonneg hh hu.1),
    abs_of_pos (slot_pos q hu.1),div_mul_eq_mul_div,div_le_iff₀ (slot_pos q hu.1)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (by unfold slot; linarith only [huq,hu.2]) hh

theorem denominator_small (hq : ‖q‖ ≤ 1/100) (hz : ‖z‖ ≤ 16) (hu : |u| ≤ 1) :
    1/2 ≤ denominator q z u := by
  have h₁ : quadratic q ≤ (1/100:ℝ)^2 :=
    (quadratic_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) hq 2)
  have h₂ : quadratic z ≤ (16:ℝ)^2 :=
    (quadratic_norm _).trans (pow_le_pow_left₀ (norm_nonneg _) hz 2)
  have h₃ : |q ⬝ᵥ z| ≤ 1 := by
    rw [← sq_le_sq₀ (abs_nonneg _) zero_le_one,sq_abs]
    apply (square_pair q z).trans
    linarith only [mul_le_mul h₁ h₂ (quadratic_nonneg z) (sq_nonneg _)]
  have h₄ : |u * (q ⬝ᵥ z)| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hu h₃ (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold denominator
  linarith only [(abs_le.mp h₄).1,
    mul_nonneg (mul_nonneg (sq_nonneg u) (quadratic_nonneg q)) (quadratic_nonneg z)]

theorem local_radius (hq : ‖q‖ ≤ 1/100) (hd : 0 < denominator q z 1)
    (hp : ‖path q z 1‖ ≤ 1) : ‖z‖ ≤ 3 := by
  let x := path q z 1
  have h₁ : quadratic x ≤ 1 :=
    (quadratic_norm x).trans (pow_le_one₀ (norm_nonneg _) hp)
  have h₂ := denominator_small hq (show ‖x‖ ≤ 16 from
    le_trans hp (by norm_num)) (show |(-1:ℝ)| ≤ 1 by norm_num)
  have he := quadratic_path q x (-1)
  rw [show path q x (-1) = z from path_reverse hd] at he
  have hr : quadratic z ≤ 2 := by
    rw [he,div_le_iff₀ (by linarith only [h₂])]
    linarith only [h₁,h₂]
  refine (Collision.norm_le_radius z).trans ?_
  change radius z ≤ 3
  apply (sq_le_sq₀ (show 0 ≤ radius z from Real.sqrt_nonneg _) (by norm_num)).mp
  unfold quadratic at hr
  linarith only [hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
