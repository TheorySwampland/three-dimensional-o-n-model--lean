module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Operator

/-! Use a common normalization r larger than every dᵢ + ‖Bᵢ‖. After
subtracting the two precisions from rI the scalar transfer is nonnegative
and controls the block transfer entry by entry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {r : ℝ}

def scalar (J : V → V → ℝ) (d : V → ℝ) (r : ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => (if i = j then r - d i else 0) + J i j

def blocks (J : V → V → ℝ) (d : V → ℝ) (B : V → Matrix κ κ ℝ) (r : ℝ) :
    Matrix V V (Matrix κ κ ℝ) :=
  Matrix.of fun i j => scalar J d r i j • (1 : Matrix κ κ ℝ) - if i = j then B i else 0

def transfer (J : V → V → ℝ) (d : V → ℝ) (r : ℝ) := r⁻¹ • scalar J d r

def lifted (J : V → V → ℝ) (d : V → ℝ) (B : V → Matrix κ κ ℝ) (r : ℝ) :=
  r⁻¹ • blocks J d B r

omit [DecidableEq V] in
theorem exists_scale (d : V → ℝ) (B : V → Matrix κ κ ℝ) :
    ∃ r : ℝ, 0 < r ∧ ∀ i, d i + ‖B i‖ ≤ r := by
  let f (i : V) := |d i| + ‖B i‖
  have hn (i : V) : 0 ≤ f i := add_nonneg (abs_nonneg _) (norm_nonneg _)
  refine ⟨(∑ i, f i) + 1, add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hn i) one_pos, ?_⟩
  exact fun i => (add_le_add (le_abs_self (d i)) le_rfl).trans
    ((single_le_sum (fun j _ => hn j) (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))

omit [Fintype V] in
theorem scalar_nonneg (hJ0 : ∀ i j, 0 ≤ J i j) (hr : ∀ i, d i ≤ r) (i j : V) :
    0 ≤ scalar J d r i j := by
  rw [scalar, of_apply]
  exact add_nonneg (ite_nonneg (sub_nonneg.mpr (hr i)) le_rfl) (hJ0 i j)

theorem transfer_small (hJ0 : ∀ i j, 0 ≤ J i j) (hd : ∀ i, ∑ j, J i j < d i)
    (hr : 0 < r) (hrd : ∀ i, d i ≤ r) : Small (transfer J d r) := by
  intro i
  have he (j : V) : ‖transfer J d r i j‖ = r⁻¹ * scalar J d r i j :=
    Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr hr.le) (scalar_nonneg hJ0 hrd i j))
  simp only [he, ← mul_sum, scalar, of_apply, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
  rw [inv_mul_lt_iff₀ hr, mul_one]
  linarith only [hd i]

omit [Fintype V] in
theorem blocks_le (hJ0 : ∀ i j, 0 ≤ J i j) (hB : ∀ i, (B i).PosSemidef)
    (hrd : ∀ i, d i + ‖B i‖ ≤ r) :
    Dominates (scalar J d r) (blocks J d B r) := by
  intro i j
  rw [blocks, Matrix.of_apply]
  by_cases he : i = j
  · subst j
    rw [ite_eq_left rfl]
    refine damp_norm (hB i) ?_
    rw [scalar, Matrix.of_apply, ite_eq_left rfl]
    linarith only [hrd i, hJ0 i i]
  · rw [ite_eq_right he, sub_zero, scalar, of_apply, ite_eq_right he, zero_add, norm_smul,
      Real.norm_of_nonneg (hJ0 i j)]
    exact mul_le_of_le_one_right (hJ0 i j) (unit_le κ)

omit [Fintype V] in
theorem lifted_le (hJ0 : ∀ i j, 0 ≤ J i j) (hB : ∀ i, (B i).PosSemidef)
    (hr : 0 < r) (hrd : ∀ i, d i + ‖B i‖ ≤ r) :
    Dominates (transfer J d r) (lifted J d B r) :=
  (blocks_le hJ0 hB hrd).smul (inv_nonneg.mpr hr.le)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
