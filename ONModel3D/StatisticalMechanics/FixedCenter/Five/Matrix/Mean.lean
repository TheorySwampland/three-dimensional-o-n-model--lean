module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Frame
import Mathlib.Tactic

/-! The orthogonal projection removing the common velocity of all replicas. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix Real

variable {κ : Type*} [Fintype κ]

/-- Arithmetic mean over a replica group. -/
def average (x : κ → ℝ) : ℝ := (∑ i, x i) / Fintype.card κ

theorem sum_eq_card_mul_average [Nonempty κ] (x : κ → ℝ) :
    ∑ i, x i = Fintype.card κ * average x := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  rw [average, mul_div_cancel₀ _ hn]

theorem average_const [Nonempty κ] (r : ℝ) : average (fun _ : κ => r) = r := by
  have hn : (Fintype.card κ : ℝ) ≠ 0 := by positivity
  simp [average, mul_div_cancel_left₀ _ hn]

theorem average_sub (x y : κ → ℝ) : average (x - y) = average x - average y := by
  simp [average, Finset.sum_sub_distrib, sub_div]

theorem average_smul (r : ℝ) (x : κ → ℝ) : average (r • x) = r * average x := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

theorem average_option_sum {R : Type*} [Fintype R] [Nonempty R]
    (x : Option (R ⊕ R) → ℝ) :
    average x =
      (x none + Fintype.card R * average (fun i => x (some (.inl i))) +
        Fintype.card R * average (fun i => x (some (.inr i)))) / (2 * Fintype.card R + 1) := by
  rw [average, Fintype.sum_option, Fintype.sum_sum_type, Fintype.card_option,
    Fintype.card_sum, ← sum_eq_card_mul_average, ← sum_eq_card_mul_average]
  push_cast
  ring

variable [DecidableEq κ]

/-- Projection orthogonal to the constant replica vectors. -/
def center (κ : Type*) [Fintype κ] [DecidableEq κ] : Matrix κ κ ℝ :=
  1 - (Fintype.card κ : ℝ)⁻¹ • vecMulVec (fun _ => 1) (fun _ => 1)

theorem center_mulVec (x : κ → ℝ) : center κ *ᵥ x = x - fun _ => average x := by
  rw [center, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, outer_mulVec]
  ext i
  simp [average, dotProduct, div_eq_inv_mul]

theorem center_symm : (center κ).IsSymm := by
  unfold Matrix.IsSymm
  rw [center, transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]

theorem center_fix {x : κ → ℝ} (hx : average x = 0) : center κ *ᵥ x = x := by
  rw [center_mulVec, hx]
  exact sub_zero x

theorem center_const [Nonempty κ] (r : ℝ) : center κ *ᵥ (fun _ => r) = 0 := by
  rw [center_mulVec, average_const, sub_self]

theorem average_center [Nonempty κ] (x : κ → ℝ) : average (center κ *ᵥ x) = 0 := by
  rw [center_mulVec, average_sub, average_const, sub_self]

theorem center_idem [Nonempty κ] : center κ * center κ = center κ := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← Matrix.mulVec_mulVec, center_fix (average_center _)]

theorem center_dot (x y : κ → ℝ) : (center κ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ center κ *ᵥ y := by
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, center_symm.eq]

theorem center_sq [Nonempty κ] (x : κ → ℝ) :
    (center κ *ᵥ x) ⬝ᵥ (center κ *ᵥ x) = x ⬝ᵥ (center κ *ᵥ x) := by
  rw [center_dot, Matrix.mulVec_mulVec, center_idem]

theorem skew_center_const [Nonempty κ] {e k : κ → ℝ} (h : Frame (center κ) e k)
    (a ε r : ℝ) : skew (center κ) e k a ε *ᵥ (fun _ => r) = 0 := by
  have he : e ⬝ᵥ (fun _ => r) = 0 := by
    rw [← h.fix_e, center_dot, center_const, dotProduct_zero]
  have hk : k ⬝ᵥ (fun _ => r) = 0 := by
    rw [← h.fix_k, center_dot, center_const, dotProduct_zero]
  simp [skew_mulVec, turn, he, hk, center_const]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
