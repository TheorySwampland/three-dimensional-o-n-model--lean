module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Quadratic optimization and the dual energy comparison for the gradient
bound in os/vector/surface.md, lines 114–120, equation (8). -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

theorem sum_sq_le {ι : Type*} (E : Finset ι) (v : ι → ℝ) {C D : ℝ} (hc : 0 < C)
    (h : ∀ w : ι → ℝ, (∑ i ∈ E, w i * v i) ≤ C * (∑ i ∈ E, (w i)^2) / 2 + D) :
    (∑ i ∈ E, (v i)^2) ≤ 2 * C * D := by
  have hv := h (fun i => v i / C)
  simp only [div_mul_eq_mul_div, ← sq, div_pow, ← Finset.sum_div] at hv
  field_simp at hv
  linarith only [hv]

theorem dual_sq_le {ι : Type*} (E : Finset ι) (v w : ι → ℝ) {A : ℝ}
    (ha : (∑ i ∈ E, v i ^ 2) ≤ A) (hb : (∑ i ∈ E, w i * v i) = A) :
    A ≤ ∑ i ∈ E, w i ^ 2 := by
  have h : 2 * A ≤ (∑ i ∈ E, w i ^ 2) + ∑ i ∈ E, v i ^ 2 := by
    rw [← hb, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by rw [← mul_assoc]; exact two_mul_le_add_sq _ _
  linarith only [ha, h]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
