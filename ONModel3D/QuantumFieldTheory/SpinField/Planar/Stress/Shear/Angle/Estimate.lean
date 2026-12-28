module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle.Action
import Mathlib.Tactic.Module

/-! The special conformal term in the divergence inequality is
controlled by the two translation norms with a fourth power of the
radius. The constants are independent of the diameter and its width. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle

open QFTInfra.Foundation QFTInfra.CFT Stress.Geometry
open Real Filter Matrix
open scoped Topology RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {P K : Fin 3 → Point 2 → E} {r : ℝ}

private theorem two_term (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  rw [norm_add_sq_real]
  have hn := sq_nonneg ‖x - y‖
  rw [norm_sub_sq_real] at hn
  linarith only [hn]

private theorem three_term (x y z : E) :
    ‖x + y + z‖ ^ 2 ≤ 3 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2) := by
  have hx := sq_nonneg ‖x - y‖
  have hy := sq_nonneg ‖x - z‖
  have hz := sq_nonneg ‖y - z‖
  rw [norm_sub_sq_real] at hx hy hz
  rw [norm_add_sq_real, norm_add_sq_real, inner_add_left]
  linarith only [hx, hy, hz]

private theorem four_term (x y z w : E) :
    ‖x + y + (z + w)‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 + ‖y‖ ^ 2 + ‖z‖ ^ 2 + ‖w‖ ^ 2) := by
  linarith only [two_term (x + y) (z + w), two_term x y, two_term z w]

private theorem smul_square (r : ℝ) (x : E) :
    ‖r • x‖ ^ 2 = r ^ 2 * ‖x‖ ^ 2 := by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem Lowering.base_eq (hl : Lowering P K r) : base K = r ^ 4 * base P := by
  simp only [base, Fin.sum_univ_three, hl.north, hl.side (by decide : (0 : Fin 3) ≠ 1),
    hl.side (by decide : (0 : Fin 3) ≠ 2), smul_square, norm_neg]
  ring

private theorem center_estimate (hl : Lowering P K r) (hp : ∀ i, Regular (P i)) :
    ‖test (K 0) 0‖ ^ 2 ≤ r ^ 4 *
      (4 * ‖test (P 0) 0‖ ^ 2 + 256 / 9 * ‖P 0 (e 0)‖ ^ 2 +
        64 / 9 * (‖test (P 1) 1‖ ^ 2 + ‖test (P 2) 2‖ ^ 2)) := by
  rw [hl.north_trace hp, smul_square, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ r ^ 4 by positivity)
  refine (four_term _ _ _ _).trans ?_
  simp only [smul_square]
  exact le_of_eq (by ring)

private theorem edge_estimate (hl : Lowering P K r) (hp : ∀ i, Regular (P i))
    {a : Fin 3} (ha : 0 ≠ a) :
    ‖test (K a) 0‖ ^ 2 ≤ r ^ 4 *
      (3 * ‖test (P a) 0‖ ^ 2 + 16 / 3 * ‖P a (e 0)‖ ^ 2 +
        16 / 3 * ‖test (P 0) a‖ ^ 2) := by
  rw [hl.side_trace hp ha, smul_square, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ r ^ 4 by positivity)
  refine (three_term _ _ _).trans ?_
  simp only [smul_square, norm_neg]
  exact le_of_eq (by ring)

private theorem tangent_estimate (hl : Lowering P K r) (hp : ∀ i, Regular (P i))
    {a b : Fin 3} (ha : 0 ≠ a) (hb : 0 ≠ b) (hab : a ≠ b) :
    ‖first (K 0) (e 0) (e a)‖ ^ 2 + ‖first (K a) (e 0) (e a)‖ ^ 2 +
      ‖first (K b) (e 0) (e a)‖ ^ 2 ≤ r ^ 4 * (
        2 * ‖first (P 0) (e 0) (e a)‖ ^ 2 + 2 * ‖first (P a) (e 0) (e a)‖ ^ 2 +
        ‖first (P b) (e 0) (e a)‖ ^ 2 + 8 * (‖P 0 (e 0)‖ ^ 2 + ‖P a (e 0)‖ ^ 2)) := by
  rw [(hl.north_deriv hp ha).1, (hl.side_deriv hp ha).1,
    (hl.perp_deriv hp ha hb hab).1, sub_eq_add_neg, smul_square, smul_square, smul_square,
    neg_sq, ← mul_add, ← mul_add, ← pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (show 0 ≤ r ^ 4 by positivity)
  have hx := two_term (first (P 0) (e 0) (e a)) ((2 : ℝ) • P a (e 0))
  have hy := two_term ((2 : ℝ) • P 0 (e 0)) (-first (P a) (e 0) (e a))
  simp only [smul_square, norm_neg] at hx hy
  linarith only [hx, hy]

theorem Lowering.estimate (hl : Lowering P K r) (hp : ∀ i, Regular (P i)) :
    cost K ≤ r ^ 4 * (10 * cost P + 45 * base P) := by
  have h₁ : (0 : Fin 3) ≠ 1 := by decide
  have h₂ : (0 : Fin 3) ≠ 2 := by decide
  have h := add_le_add (add_le_add (add_le_add (center_estimate hl hp) (edge_estimate hl hp h₁))
    (edge_estimate hl hp h₂)) (add_le_add (tangent_estimate hl hp h₁ h₂ (by decide))
      (tangent_estimate hl hp h₂ h₁ (by decide)))
  simp only [cost, base, Fin.sum_univ_three, test_one, test_two] at h ⊢
  refine le_trans (le_of_eq ?_) (h.trans ?_)
  · ring
  · apply sub_nonneg.mp
    ring_nf
    positivity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Angle
end
