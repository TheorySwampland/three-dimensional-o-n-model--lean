module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Transfer
import Mathlib.Tactic.Abel

/-! Scalar and block precisions in terms of the corresponding transfer
matrices. Symmetry on the site index and self-adjointness of the damping
make the two transfers Hermitian. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {r : ℝ}

def scalarForm (J : V → V → ℝ) (d : V → ℝ) : Matrix V V ℝ :=
  diagonal d - Matrix.of J

def blockForm (J : V → V → ℝ) (d : V → ℝ) (B : V → Matrix κ κ ℝ) :
    Matrix V V (Matrix κ κ ℝ) :=
  diagonal (fun i => d i • (1 : Matrix κ κ ℝ) + B i) -
    Matrix.of (fun i j => J i j • (1 : Matrix κ κ ℝ))

omit [Fintype V] in
theorem scalar_precision (J : V → V → ℝ) (d : V → ℝ) (hr : 0 < r) :
    scalarForm J d = r • (1 - transfer J d r) := by
  rw [transfer, smul_sub, smul_inv_smul₀ hr.ne']
  ext i j
  by_cases h : i = j
  · subst j
    simp [scalarForm, scalar]
    ring
  simp [scalarForm, scalar, h]

omit [Fintype V] [Fintype κ] in
theorem block_precision (J : V → V → ℝ) (d : V → ℝ) (B : V → Matrix κ κ ℝ) (hr : 0 < r) :
    blockForm J d B = r • (1 - lifted J d B r) := by
  rw [lifted, smul_sub, smul_inv_smul₀ hr.ne']
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    simp only [blockForm, blocks, scalar, Matrix.sub_apply, diagonal_apply_eq, of_apply,
      ite_true, Matrix.smul_apply, Matrix.one_apply_eq, add_smul, sub_smul]
    abel
  simp [blockForm, blocks, scalar, h]

omit [Fintype V] in
theorem transfer_symm (hJ : ∀ i j, J i j = J j i) (d : V → ℝ) (r : ℝ) :
    (transfer J d r).IsHermitian := by
  rw [Matrix.IsHermitian, transfer, conjTranspose_smul, star_trivial]
  congr 1
  ext i j
  by_cases h : i = j
  · subst j; simp
  simp [scalar, h, (Ne.symm h), hJ j i]

omit [Fintype V] in
theorem lifted_symm (hJ : ∀ i j, J i j = J j i) (d : V → ℝ)
    (hB : ∀ i, (B i).PosSemidef) (r : ℝ) :
    (lifted J d B r).IsHermitian := by
  rw [Matrix.IsHermitian, lifted, conjTranspose_smul, star_trivial]
  congr 1
  apply Matrix.ext
  intro i j
  by_cases h : i = j
  · subst j
    rw [conjTranspose_apply, blocks, of_apply, ite_eq_left rfl, star_sub, star_smul, star_one,
      star_trivial, Matrix.star_eq_conjTranspose, (hB i).isHermitian.eq]
  simp only [blocks, conjTranspose_apply, scalar, of_apply, ite_eq_right h, ite_eq_right (Ne.symm h),
    star_sub, star_zero, star_smul, star_trivial, star_one, hJ j i]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
