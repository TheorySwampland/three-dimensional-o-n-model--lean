module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Noise
import Mathlib.Tactic.Ring

/-! A common pointwise bound for the square of every radial
divided difference on the amplitude interval. The majorant uses
only the ideal signals and the squared displacement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial

open UniqueCFT.Report (Law)
open Draw (Stable variation)

variable {I J A : Type} [Fintype I] [Fintype J] [Fintype A]
  {T : (I → ℝ) → Law A} {lo t a b K : ℝ}

def rate (t lo p q u : ℝ) :=
  (t^2 / (lo/2)^3)^2 * (2*p + 2*u) + ((t*lo)⁻¹)^2 * (16 * (q+u))

def price (K t lo : ℝ) (x y : Slot I J → ℝ) :=
  K^2 * rate t lo (power x) ((energy x-1)^2) (‖y-x‖^2)

theorem point (h : Stable T K) (hl : 0 < lo) (ha : lo ≤ a) (hb : lo ≤ b)
    (ht : 0 < t) (x y : Slot I J → ℝ) :
    variation (table J t T (a • y)) (table J t T (b • y)) ^ 2 ≤
      price K t lo x y * (a-b)^2 := by
  have h₁ := h.bound (read t (a • y)) (read t (b • y))
  have hn : 0 ≤ variation (T (read t (a • y))) (T (read t (b • y))) :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine (pow_le_pow_left₀ hn h₁ 2).trans ?_
  rw [price,mul_pow,mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg K)
  have hp := power_nonneg x
  unfold rate
  by_cases hq : 1/4 ≤ energy y
  · refine (pow_le_pow_left₀ (norm_nonneg _) (good hl ha hb hq t) 2).trans ?_
    rw [mul_pow,sq_abs,show t^2 * ‖main y‖ / (lo/2)^3 =
      (t^2/(lo/2)^3)*‖main y‖ by ring,mul_pow]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (main_move x y) (sq_nonneg _)).trans
      (le_add_of_nonneg_right (by positivity))) (sq_nonneg _)
  refine (pow_le_pow_left₀ (norm_nonneg _) (overall hl ha hb ht y) 2).trans ?_
  rw [mul_pow,sq_abs]
  exact mul_le_mul_of_nonneg_right
    ((le_mul_of_one_le_right (sq_nonneg _) (rare (lt_of_not_ge hq) x)).trans
      (le_add_of_nonneg_left (by positivity))) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Radial
end
