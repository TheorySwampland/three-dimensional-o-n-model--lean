module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Factor

/-! The block covariance is dominated in Euclidean operator norm by the
scalar Green function. This consequence applies to any finite Gram
factorization satisfying the bounds supplied by Green.factor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {r : ℝ}

theorem norm_of_vector {M : Matrix κ κ ℝ} (hr : 0 ≤ r) (h : ∀ f : κ → ℝ,
    ∑ k, (∑ j, M k j * f j)^2 ≤ r^2 * ∑ j, (f j)^2) : ‖M‖ ≤ r := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hr fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg _))).mp ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  exact h x.ofLp

omit [Fintype V] [DecidableEq V] in
theorem block_bound {L : Type*} [Fintype L]
    {G : V × κ → V × κ → ℝ} {C : V → V → ℝ}
    {H : V → L → Matrix κ κ ℝ} {A : V → L → ℝ}
    (hA : ∀ i l, 0 ≤ A i l)
    (hH : ∀ i l (f : κ → ℝ), ∑ k, (∑ j, H i l k j * f j)^2 ≤ A i l ^ 2 * ∑ j, (f j)^2)
    (hG : ∀ x y, G x y = ∑ l, ∑ m, H x.1 l x.2 m * H y.1 l y.2 m)
    (hC : ∀ i j, C i j = ∑ l, A i l * A j l) (i j : V) :
    ‖(Matrix.of fun k l => G (i,k) (j,l))‖ ≤ C i j := by
  have he : (Matrix.of fun k l => G (i,k) (j,l)) = ∑ a, H i a * (H j a)ᴴ := by
    ext k l
    simp only [Matrix.of_apply, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply,
      star_trivial]
    exact hG _ _
  rw [he, hC]
  refine norm_sum_le_of_le _ fun a _ => (norm_mul_le _ _).trans ?_
  rw [Matrix.l2_opNorm_conjTranspose]
  exact mul_le_mul (norm_of_vector (hA i a) (hH i a)) (norm_of_vector (hA j a) (hH j a))
    (norm_nonneg _) (hA i a)

omit [Fintype V] [DecidableEq V] in
theorem scalar_nonnegative {L : Type*} [Fintype L]
    {C : V → V → ℝ} {A : V → L → ℝ} (hA : ∀ i l, 0 ≤ A i l)
    (hC : ∀ i j, C i j = ∑ l, A i l * A j l) (i j : V) : 0 ≤ C i j := by
  rw [hC]
  exact sum_nonneg fun _ _ => mul_nonneg (hA _ _) (hA _ _)

omit [Fintype V] [DecidableEq V] in
theorem block_action_le {L : Type*} [Fintype L]
    {G : V × κ → V × κ → ℝ} {C : V → V → ℝ}
    {H : V → L → Matrix κ κ ℝ} {A : V → L → ℝ}
    (hA : ∀ i l, 0 ≤ A i l)
    (hH : ∀ i l (f : κ → ℝ), ∑ k, (∑ j, H i l k j * f j)^2 ≤ A i l ^ 2 * ∑ j, (f j)^2)
    (hG : ∀ x y, G x y = ∑ l, ∑ m, H x.1 l x.2 m * H y.1 l y.2 m)
    (hC : ∀ i j, C i j = ∑ l, A i l * A j l) (i j : V) (f : κ → ℝ) :
    ∑ k, (∑ l, G (i,k) (j,l) * f l)^2 ≤ C i j ^ 2 * ∑ l, (f l)^2 :=
  bound_vector (block_bound hA hH hG hC i j) f

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
