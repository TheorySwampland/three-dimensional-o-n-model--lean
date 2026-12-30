module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Radial.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Noise.Control
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A radial error with a small slope on a large ball is controlled
by two continuous functions of the window readings. The fourth power
is needed only for the target, not for a perturbed reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair

open Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {C N P ε a b : ℝ} {φ : E → ℝ}

def price (C N ε u v : ℝ) := ε^2*N^2 + C^2*(4*u + 16/N^2*v)

omit [NormedSpace ℝ E] in
private theorem tail (hN : 0 < N) (y z : E) (hy : N < ‖y‖) :
    ‖y‖^2 ≤ 4*‖y-z‖^2 + 16/N^2*‖z‖^4 := by
  by_cases hd : ‖y‖ ≤ 2*‖y-z‖
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    exact (pow_le_pow_left₀ (norm_nonneg _) hd 2).trans_eq (by ring)
  have hz : ‖y‖ ≤ 2*‖z‖ := by linarith only [norm_le_norm_sub_add y z,hd]
  refine le_add_of_nonneg_of_le (by positivity) ?_
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz 2)
    (pow_le_pow_left₀ hN.le (hy.le.trans hz) 2) (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

private theorem global_bound (hf : Differentiable ℝ φ) (hc : ∀ x, ‖fderiv ℝ φ x‖ ≤ C) (x y : E) :
    |φ x - φ y| ≤ C * ‖x-y‖ :=
  (convex_univ (𝕜 := ℝ) (E := E)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf z) (fun z _ => hc z) (Set.mem_univ y) (Set.mem_univ x)

private theorem radial (hf : Differentiable ℝ φ) (hc : ∀ x, ‖fderiv ℝ φ x‖ ≤ C)
    (he : ∀ x, ‖x‖ ≤ P*N → ‖fderiv ℝ φ x‖ ≤ ε)
    (hN : 0 < N) (ha : |a| ≤ P) (hb : |b| ≤ P) (y z : E) :
    |φ (a • y) - φ (b • y)|^2 ≤ price C N ε (‖y-z‖^2) (‖z‖^4) * (a-b)^2 := by
  have hsq {K : ℝ} (hs : |φ (a • y) - φ (b • y)| ≤ K * ‖a • y - b • y‖) :
      |φ (a • y) - φ (b • y)|^2 ≤ K^2 * ‖y‖^2 * (a-b)^2 := by
    refine (pow_le_pow_left₀ (abs_nonneg _) hs 2).trans_eq ?_
    rw [← sub_smul,norm_smul,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs]
    ring
  unfold price
  by_cases hy : ‖y‖ ≤ N
  · have hm {k : ℝ} (hk : |k| ≤ P) : k • y ∈ closedBall (0:E) (P*N) := by
      rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hk hy (norm_nonneg _) ((abs_nonneg _).trans hk)
    have hs := (convex_closedBall (0:E) (P*N)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => hf w) (fun w hw => he w (mem_closedBall_zero_iff.mp hw)) (hm hb) (hm ha)
    refine (hsq hs).trans (mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg ?_
      (by positivity)) (sq_nonneg _))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hy 2) (sq_nonneg _)
  refine (hsq (global_bound hf hc _ _)).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_of_le (by positivity) ?_) (sq_nonneg _))
  exact mul_le_mul_of_nonneg_left (tail hN y z (lt_of_not_ge hy)) (sq_nonneg _)

theorem point (hf : Differentiable ℝ φ) (hc : ∀ x, ‖fderiv ℝ φ x‖ ≤ C)
    (he : ∀ x, ‖x‖ ≤ P*N → ‖fderiv ℝ φ x‖ ≤ ε)
    (hN : 0 < N) (ha : |a| ≤ P) (hb : |b| ≤ P) (x y z : E) :
    |φ x - φ (b • y)|^2 ≤ 2 * (C^2 * ‖x-a • y‖^2 +
      price C N ε (‖y-z‖^2) (‖z‖^4) * (a-b)^2) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (global_bound hf hc x (a • y)) 2
  rw [mul_pow,sq_abs] at h
  have h' := radial hf hc he hN ha hb y z
  rw [sq_abs] at h' ⊢
  linarith only [h,h',sq_nonneg (φ x - 2*φ (a • y) + φ (b • y))]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Normalize.Coin.Pair
end
