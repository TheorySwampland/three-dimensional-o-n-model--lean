module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Prediction.Magnetic
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Growth
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The magnetic unit at a large multiple of a scale is a small fraction of
the unit at that scale, uniformly in the scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner

open MeasureTheory
open NonGaussian (boxSum betaChi)
open NonGaussian.Threshold (boxSum_pos boxSum_scale)
open Critical (slidingConstant slidingConstant_pos)
open Window.Prediction (magnetic magnetic_pos magnetic_sq)

variable {μ : ProbabilityMeasure (SpinConfiguration 2)}

theorem decay (hμ : IsFreeBoundaryState betaChi μ) {η : ℝ} (hη : 0 < η) :
    ∃ k₀ : ℕ, 1 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k → ∀ r : ℕ, 1 ≤ r →
      magnetic μ (k*r) ≤ η * magnetic μ r := by
  have hs := slidingConstant_pos
  obtain ⟨n,hn⟩ := exists_nat_ge (8 * slidingConstant / η^2)
  refine ⟨n+1,Nat.le_add_left _ _,fun k hk r hr => ?_⟩
  have hk₁ : 1 ≤ k := (Nat.le_add_left 1 n).trans hk
  have hK : (0:ℝ) < k := by exact_mod_cast hk₁
  have hR : (0:ℝ) < r := by exact_mod_cast hr
  have hR' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hx := boxSum_pos hμ r
  have hl : 8 * slidingConstant ≤ η^2 * k := by
    have h : 8 * slidingConstant / η^2 ≤ k :=
      hn.trans (by exact_mod_cast (Nat.le_succ n).trans hk)
    rw [div_le_iff₀ (by positivity)] at h
    linarith only [h]
  have hm := boxSum_scale hμ (m := r) (n := k*r) hr (Nat.le_mul_of_pos_left r hk₁)
  refine le_of_sq_le_sq ?_ (mul_nonneg hη.le (magnetic_pos hμ r).le)
  rw [mul_pow,magnetic_sq hμ,magnetic_sq hμ]
  push_cast at hm ⊢
  have hkr : 0 < (k:ℝ) * r := by positivity
  rw [div_le_iff₀ (by positivity)] at hm
  have h₁ : boxSum μ (k*r) / ((k:ℝ)*r+1)^3 ≤
      slidingConstant * (boxSum μ r / (r:ℝ)^2) * ((k:ℝ)*r)^2 / ((k:ℝ)*r)^3 :=
    div_le_div₀ (by positivity) hm (by positivity)
      (pow_le_pow_left₀ hkr.le (le_add_of_nonneg_right zero_le_one) 3)
  have h₂ : boxSum μ r / (8 * (r:ℝ)^3) ≤ boxSum μ r / ((r:ℝ)+1)^3 := by
    refine div_le_div_of_nonneg_left hx.le (by positivity) ?_
    exact (pow_le_pow_left₀ (by positivity) (show (r:ℝ)+1 ≤ 2*r by linarith only [hR']) 3).trans_eq
      (by ring)
  refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₂ (by positivity)))
  have he : slidingConstant * (boxSum μ r / (r:ℝ)^2) * ((k:ℝ)*r)^2 / ((k:ℝ)*r)^3 =
      8 * slidingConstant * (boxSum μ r / (8 * (r:ℝ)^3 * k)) := by
    field_simp
  have he' : η^2 * (boxSum μ r / (8 * (r:ℝ)^3)) =
      η^2 * k * (boxSum μ r / (8 * (r:ℝ)^3 * k)) := by
    field_simp
  rw [he,he']
  exact mul_le_mul_of_nonneg_right hl (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Opening.Guard.Corner
