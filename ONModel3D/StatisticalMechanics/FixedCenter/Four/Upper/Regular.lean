module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper.RegularBase

/-! The regular-pair majorant and its weighted residual terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper


variable {I : Type} [Fintype I] {d : Data I} {u h M z t L : ℝ} (b : Bins d M L)

def Bins.residual (a : I → ℝ) (t σ : ℝ) (i j : I) : ℝ :=
  a i ^ 2 * b.mask t i j + a j ^ 2 * b.mask t i j + 2 * σ ^ 2 * b.mask t i j

def Bins.regular (g : I → I → ℝ) (a : I → ℝ) (t σ : ℝ) (i j : I) : ℝ :=
  1152 * M * g i j ^ 2 + 48 / σ * b.residual a t σ i j

variable (q : Control d u h M z t L) {σ : ℝ}
include q

theorem Bins.regular_nonneg (g : I → I → ℝ) (a : I → ℝ) (hs : 0 < σ) (i j : I) :
    0 ≤ b.regular g a t σ i j := by
  have hm := q.Mpos
  have hJ := b.mask_nonneg q i j
  unfold Bins.regular Bins.residual
  positivity

theorem Bins.pay_regular {g : I → I → ℝ} {a : I → ℝ}
    (hs : 0 < σ) (i j : I) (hi : b.Typical i) (hj : b.Typical j)
    (hk : b.Retained i j) (hg : d.K i j ≤ g i j + a i + a j) :
    M * charge d t L i j ≤ b.regular g a t σ i j := by
  rw [Bins.regular, Bins.residual, Bins.mask, ite_eq_left ⟨hi, hj⟩]
  exact (b.typical_charge q i j hi hj hk).trans
    (split_cost q.Mpos (q.basic.K_nonneg i j) (q.joint_nonneg i j)
      (b.joint_typical q i j hi) hg hs)

theorem Bins.weighted_row (a : I → ℝ) :
    total h (fun i j => a i ^ 2 * b.mask t i j) ≤ 8 * M ^ 2 * ∑ i, a i ^ 2 := by
  rw [Finset.mul_sum]
  refine total_rows fun i => ?_
  rw [← Finset.mul_sum, mul_left_comm h _, mul_comm (8 * M ^ 2)]
  exact mul_le_mul_of_nonneg_left (b.mask_row_bound q i) (sq_nonneg _)

theorem Bins.weighted_col (a : I → ℝ) :
    total h (fun i j => a j ^ 2 * b.mask t i j) ≤ 12 * M ^ 2 * ∑ i, a i ^ 2 := by
  rw [Finset.mul_sum]
  refine total_cols fun j => ?_
  rw [← Finset.mul_sum, mul_left_comm h _, mul_comm (12 * M ^ 2)]
  exact mul_le_mul_of_nonneg_left (b.mask_col_bound q j) (sq_nonneg _)

theorem Bins.residual_total {V : ℝ} {a : I → ℝ} (hv : (∑ i, a i ^ 2) ≤ V) :
    total h (b.residual a t σ) ≤ 20 * M ^ 2 * V + 4 * σ ^ 2 * ∑ i, d.A i := by
  unfold Bins.residual
  rw [total_add, total_add, total_mul h (2 * σ ^ 2)]
  refine add_le_add ((add_le_add (b.weighted_row q a) (b.weighted_col q a)).trans ?_) ?_
  · linarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg M)]
  have h₁ := total_rows (b.mask_row q)
  rw [← Finset.mul_sum] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 2 * σ ^ 2)).trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Upper
end
