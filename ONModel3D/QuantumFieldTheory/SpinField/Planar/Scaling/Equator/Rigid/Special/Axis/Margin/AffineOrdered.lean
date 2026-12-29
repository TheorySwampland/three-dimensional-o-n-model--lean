module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.AffineIntegral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Order
import Mathlib.Tactic.Ring

/-! Positive dilation preserves time ordering and cancels both test weights in the pair integral. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Critical MeasureTheory QFTInfra.Foundation
open Projection.Inversion (orderPhase orderedKernel ordered)
open UniqueCFT.Diamond (minkowski minkowski_diag_smul)

theorem affine_orderedKernel (Δ C : ℝ) {a b : ℝ} (hab : 0 < a + b) (x y : Point 2) :
    orderedKernel Δ C (affine a b hab x) (affine a b hab y) =
      (((a + b) / 2) ^ (-(2 * Δ)) : ℝ) * orderedKernel Δ C x y := by
  let r := (a + b) / 2
  have hr : 0 < r := half_pos hab
  have hd : affine a b hab x - affine a b hab y = r • (x - y) := by
    rw [affine_apply hab x, affine_apply hab y, add_sub_add_left_eq_sub, smul_sub]
  have hi : minkowski (affine a b hab x - affine a b hab y)
      (affine a b hab x - affine a b hab y) = r ^ (2 : ℕ) * minkowski (x - y) (x - y) := by
    rw [hd, minkowski_diag_smul]
  have ht : affine a b hab x 0 < affine a b hab y 0 ↔ x 0 < y 0 := by
    rw [affine_apply_zero hab x, affine_apply_zero hab y, add_lt_add_iff_left,
      mul_lt_mul_iff_of_pos_left hr]
  have hp : orderPhase Δ (affine a b hab x) (affine a b hab y) = orderPhase Δ x y := by
    simp only [orderPhase,hi,mul_pos_iff_of_pos_left (pow_pos hr _),ht]
  have hs : (r ^ (2 : ℕ)) ^ (-Δ) = r ^ (-(2 * Δ)) := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
    congr 1
    push_cast
    ring
  unfold orderedKernel
  rw [hp, hi, abs_mul, abs_of_nonneg (sq_nonneg r), Real.mul_rpow (sq_nonneg r) (abs_nonneg _), hs]
  push_cast
  ring

theorem affine_ordered_integral (Δ C : ℝ) {a b : ℝ} (hab : 0 < a + b) (f g : RealTest) :
    (∫ u, ordered Δ C (affineTest Δ hab f) (affineTest Δ hab g) u) =
      ∫ u, ordered Δ C f g u := by
  let r := (a + b) / 2
  have hr : 0 < r := half_pos hab
  have hpow : r ^ (6 : ℕ) * r ^ (Δ - 3) * r ^ (Δ - 3) * r ^ (-(2 * Δ)) = 1 := by
    rw [← Real.rpow_natCast r 6, ← Real.rpow_add hr, ← Real.rpow_add hr, ← Real.rpow_add hr]
    have he : ((6 : ℕ) : ℝ) + (Δ - 3) + (Δ - 3) + -(2 * Δ) = 0 := by
      push_cast
      ring
    rw [he, Real.rpow_zero]
  have hc := congrArg Complex.ofReal hpow
  simp only [Complex.ofReal_mul, Complex.ofReal_one] at hc
  calc
    _ = r ^ (6 : ℕ) • ∫ u : Point 2 × Point 2,
        ordered Δ C (affineTest Δ hab f) (affineTest Δ hab g)
          (affine a b hab u.1, affine a b hab u.2) := affine_integral_prod hab _
    _ = _ := by
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun u => ?_)
      dsimp only
      calc
        _ = ((r ^ (6 : ℕ) : ℝ) : ℂ) * (r ^ (Δ - 3) : ℝ) * (r ^ (Δ - 3) : ℝ) *
              (r ^ (-(2 * Δ)) : ℝ) * ordered Δ C f g u := by
          simp only [ordered, Complex.real_smul, affineTest_apply, Homeomorph.symm_apply_apply,
            affine_orderedKernel, Complex.ofReal_mul]
          ring
        _ = _ := by rw [hc, one_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
