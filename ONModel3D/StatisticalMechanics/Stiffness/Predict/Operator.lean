module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Axis
public import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean
import Mathlib.Tactic

/-! The covariance of two spins as an operator, continuity/real-wick.md, (1). Its
norm is at most the kernel of the marked open paths in arbitrary real fields,
and it is equal to the kernel if some axis is orthogonal to all fields. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function LayerBridge.Capacity
open LeeYang (mean covariance)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] {N : ℕ+} {J : V → V → ℝ} {h : V → SpinSpace N}

/-- The pairing of the covariance matrix with two vectors. -/
def covariancePair (J : V → V → ℝ) (h : V → SpinSpace N) (i j : V) (u w : SpinSpace N) : ℝ :=
  covariance (energyOf J h) (fun σ => ⟪u, (σ i).val⟫_ℝ) fun σ => ⟪w, (σ j).val⟫_ℝ

omit [Fintype V] in
theorem continuous_reading_spin (u : SpinSpace N) (i : V) :
    Continuous fun σ : V → Spin N => ⟪u, (σ i).val⟫_ℝ :=
  continuous_const.inner (continuous_subtypeVal.comp (continuous_apply i))

theorem covariancePair_add_left (i j : V) (u u' w : SpinSpace N) :
    covariancePair J h i j (u + u') w = covariancePair J h i j u w + covariancePair J h i j u' w := by
  have hH := continuous_energyOf (J := J) (h := h)
  have c (u : SpinSpace N) := continuous_reading_spin u i
  have c' := continuous_reading_spin w j
  simp only [covariancePair, covariance, inner_add_left, add_mul]
  rw [mean_add _ ((c u).fun_mul c') ((c u').fun_mul c') hH, mean_add _ (c u) (c u') hH]
  ring

theorem covariancePair_smul_left (i j : V) (a : ℝ) (u w : SpinSpace N) :
    covariancePair J h i j (a • u) w = a * covariancePair J h i j u w := by
  simp only [covariancePair, covariance, real_inner_smul_left, mul_assoc, mean_const_mul]
  ring

theorem covariancePair_swap (i j : V) (u w : SpinSpace N) :
    covariancePair J h i j u w = covariancePair J h j i w u := by
  simp only [covariancePair, covariance, mul_comm]

/-- The covariance matrix of the spins at `i` and `j`. -/
def covarianceOperator (J : V → V → ℝ) (h : V → SpinSpace N) (i j : V) :
    SpinSpace N →L[ℝ] SpinSpace N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w => WithLp.toLp 2 fun k => covariancePair J h i j (EuclideanSpace.single k 1) w
      map_add' := fun w w' => by
        ext k
        simp only [PiLp.add_apply]
        rw [covariancePair_swap, covariancePair_add_left, covariancePair_swap j i w,
          covariancePair_swap j i w']
      map_smul' := fun a w => by
        ext k
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [covariancePair_swap, covariancePair_smul_left, covariancePair_swap j i w] }

theorem inner_covarianceOperator (i j : V) (u w : SpinSpace N) :
    ⟪u, covarianceOperator J h i j w⟫_ℝ = covariancePair J h i j u w := by
  let L : SpinSpace N →ₗ[ℝ] ℝ :=
    { toFun := fun u => covariancePair J h i j u w
      map_add' := fun u u' => covariancePair_add_left i j u u' w
      map_smul' := fun a u => covariancePair_smul_left i j a u w }
  have h1 : u = ∑ k, u k • EuclideanSpace.single k (1:ℝ) := by
    ext l
    simp [Finset.sum_apply, Pi.single_apply]
  have h2 : covariancePair J h i j u w = ∑ k, u k * covariancePair J h i j (EuclideanSpace.single k 1) w := by
    change L u = ∑ k, u k * L (EuclideanSpace.single k 1)
    conv_lhs => rw [h1, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul]
  rw [h2, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

variable [DecidableEq V] (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
include hJ hJ0

/-- The operator norm of the covariance in arbitrary real fields. -/
theorem norm_covarianceOperator_le (i j : V) :
    ‖covarianceOperator J h i j‖ ≤ openKernel J h i j := by
  refine ContinuousLinearMap.opNorm_le_bound _ (openKernel_nonneg hJ0 i j) fun w => ?_
  set y := covarianceOperator J h i j w with hy
  rcases eq_or_ne y 0 with h0 | h0
  · rw [h0, norm_zero]
    exact mul_nonneg (openKernel_nonneg hJ0 i j) (norm_nonneg w)
  have h1 := (le_abs_self _).trans (covariance_le (h := h) hJ hJ0 i j y w)
  change covariancePair J h i j y w ≤ _ at h1
  rw [← inner_covarianceOperator, ← hy, real_inner_self_eq_norm_sq] at h1
  refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr h0)
  linarith

/-- The norm is attained on an axis which is orthogonal to all fields. -/
theorem norm_covarianceOperator_eq {e : SpinSpace N} (he : ‖e‖ = 1) (hh : ∀ x, ⟪e, h x⟫_ℝ = 0)
    (i j : V) : ‖covarianceOperator J h i j‖ = openKernel J h i j ∧
      openKernel J h i j = mean (energyOf J h) fun σ => ⟪e, (σ i).val⟫_ℝ * ⟪e, (σ j).val⟫_ℝ := by
  have h1 : openKernel J h i j =
      mean (energyOf J h) fun σ => ⟪e, (σ i).val⟫_ℝ * ⟪e, (σ j).val⟫_ℝ := by
    rw [mean_pair hJ hh, real_inner_self_eq_norm_sq, he, one_pow, one_mul]
  refine ⟨le_antisymm (norm_covarianceOperator_le hJ hJ0 i j) ?_, h1⟩
  have h2 : ⟪e, covarianceOperator J h i j e⟫_ℝ = openKernel J h i j := by
    rw [inner_covarianceOperator, covariancePair, covariance, ← h1, mean_spin hJ]
    simp [hh]
  rw [← h2]
  refine (real_inner_le_norm _ _).trans ?_
  rw [he, one_mul]
  simpa [he] using (covarianceOperator J h i j).le_opNorm e

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
