module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Green.Root
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! Each diagonal damping matrix can be subtracted from a sufficiently
large scalar multiple of the identity without increasing the operator
norm. We use the Euclidean norm for every real block. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green

open Finset

open Matrix
open scoped Matrix.Norms.L2Operator

variable {V κ : Type} [Fintype V] [Fintype κ] [DecidableEq V] [DecidableEq κ]
  {J : V → V → ℝ} {d : V → ℝ} {B : V → Matrix κ κ ℝ} {r : ℝ}

theorem unit_le (κ : Type) [Fintype κ] [DecidableEq κ] : ‖(1 : Matrix κ κ ℝ)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  exact fun _ => norm_one.le

theorem conjugate_norm (M : Matrix κ κ ℝ) (U : unitary (Matrix κ κ ℝ)) :
    ‖Unitary.conjStarAlgAut ℝ _ U M‖ = ‖M‖ := by
  rw [Unitary.conjStarAlgAut_apply, ← Unitary.coe_star, CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul]

theorem spectrum_norm {M : Matrix κ κ ℝ} (hm : M.IsHermitian) :
    ‖M‖ = ‖hm.eigenvalues‖ := by
  conv_lhs => rw [hm.spectral_theorem, conjugate_norm, Matrix.l2_opNorm_diagonal]
  rfl

theorem damp_norm {M : Matrix κ κ ℝ} (hm : M.PosSemidef) (hr : ‖M‖ ≤ r) :
    ‖r • (1 : Matrix κ κ ℝ) - M‖ ≤ r := by
  have hr₀ := (norm_nonneg _).trans hr
  have hh := hm.isHermitian
  have he : r • (1 : Matrix κ κ ℝ) - M =
      Unitary.conjStarAlgAut ℝ _ hh.eigenvectorUnitary
        (diagonal (r • (1 : κ → ℝ) - hh.eigenvalues)) := by
    have hdiag : diagonal (r • (1 : κ → ℝ) - hh.eigenvalues) =
        r • (1 : Matrix κ κ ℝ) - diagonal hh.eigenvalues := by
      rw [← diagonal_one, ← diagonal_smul, diagonal_sub]
      rfl
    rw [hdiag, map_sub, map_smul, map_one]
    exact congrArg (r • (1 : Matrix κ κ ℝ) - ·) hh.spectral_theorem
  rw [he, conjugate_norm, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hr₀]
  intro i
  have hu := (norm_le_pi_norm hh.eigenvalues i).trans ((spectrum_norm hh).symm.le.trans hr)
  have hl := hm.eigenvalues_nonneg i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, Real.norm_eq_abs]
  exact (abs_of_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _) hu))).le.trans (sub_le_self _ hl)

theorem bound_vector {M : Matrix κ κ ℝ} (hm : ‖M‖ ≤ r) (f : κ → ℝ) :
    ∑ k, (∑ j, M k j * f j)^2 ≤ r^2 * ∑ j, (f j)^2 := by
  have h₁ := M.l2_opNorm_mulVec (WithLp.toLp 2 f)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have hs := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hs
  simp only [Real.norm_eq_abs, sq_abs] at hs
  exact hs

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Green
end
