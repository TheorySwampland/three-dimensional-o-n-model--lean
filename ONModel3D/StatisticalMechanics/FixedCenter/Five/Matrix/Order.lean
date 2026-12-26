module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Hessian
import Mathlib.Tactic

/-! One-sided quadratic bounds for the velocity on a transport segment. -/

@[expose] public section
noncomputable section

namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear

open Matrix

variable {ι : Type*} [Fintype ι] {M N : Matrix ι ι ℝ} {C D r : ℝ}

theorem dot_self_nonneg (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

/-- An upper bound on the quadratic form, without requiring symmetry. -/
def Upper (M : Matrix ι ι ℝ) (C : ℝ) : Prop := ∀ x, x ⬝ᵥ M *ᵥ x ≤ C * (x ⬝ᵥ x)

theorem Upper.mono (h : Upper M C) (hCD : C ≤ D) : Upper M D :=
  fun x => (h x).trans (mul_le_mul_of_nonneg_right hCD (dot_self_nonneg x))

theorem Upper.smul (h : Upper M C) (hr : 0 ≤ r) : Upper (r • M) (r * C) := by
  intro x
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h x) hr

theorem Upper.add (h : Upper M C) (hN : Upper N D) : Upper (M + N) (C + D) := by
  intro x
  rw [Matrix.add_mulVec, dotProduct_add, add_mul]
  exact add_le_add (h x) (hN x)

variable [DecidableEq ι] {a : ι → ℝ} {L : Matrix ι ι ℝ} {s : ℝ}

theorem upper_diagonal (ha : ∀ i, a i ≤ C) : Upper (diagonal a) C := by
  intro x
  simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_right (ha i) (mul_self_nonneg _)

omit [DecidableEq ι] in
theorem Upper.of_sub_posSemidef (h : Upper M C) (hr : 0 < r)
    (hN : (M - r • N).PosSemidef) : Upper N (C / r) := by
  intro x
  have hn := hN.dotProduct_mulVec_nonneg x
  rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul] at hn
  rw [div_mul_eq_mul_div, le_div_iff₀ hr]
  linarith [h x]

theorem diagonal_add_smul_hessian_posDef (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : (diagonal a + s • hessian a L s).PosDef := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (mix_isUnit_det ha hL hs)
  have h : (diagonal a + s • hessian a L s) * mix L s = diagonal a := by
    rw [Matrix.add_mul, Matrix.smul_mul, hessian_mul_mix ha hL hs, diagonal_mul_mix,
      Matrix.mul_sub, Matrix.mul_one]
    module
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mp
  rw [Matrix.mul_assoc, h, star_eq_conjTranspose]
  simpa only [conjTranspose_mul, diagonal_conjTranspose, star_trivial] using
    (mix_posDef ha hL hs).conjTranspose

theorem diagonal_sub_smul_hessian_posDef (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : (diagonal a - (1 - s) • hessian a L s).PosDef := by
  have hc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (mix_isUnit_det ha hL hc)
  have h : (diagonal a - (1 - s) • hessian a L s) * mix L s = diagonal a * L := by
    rw [Matrix.sub_mul, Matrix.smul_mul, hessian_mul_mix ha hL hc, diagonal_mul_mix,
      Matrix.mul_sub, Matrix.mul_one]
    module
  apply (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).mp
  rw [Matrix.mul_assoc, h, star_eq_conjTranspose, mix, conjTranspose_add, conjTranspose_smul,
    conjTranspose_smul, star_trivial, star_trivial, conjTranspose_one, Matrix.add_mul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc]
  exact (hL.smul (sub_pos.mpr hs.2)).add_posSemidef
    (((PosDef.diagonal ha).posSemidef.conjTranspose_mul_mul_same L).smul hs.1)

theorem upper_hessian (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (ha1 : ∀ i, a i ≤ 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Upper (hessian a L s) (1 / (1 - s)) :=
  (upper_diagonal ha1).of_sub_posSemidef (sub_pos.mpr hs.2)
    (diagonal_sub_smul_hessian_posDef ha hL ⟨hs.1.le, hs.2⟩).posSemidef

theorem upper_neg_hessian (ha : ∀ i, 0 < a i) (hL : (diagonal a * L).PosDef)
    (ha1 : ∀ i, a i ≤ 1) (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    Upper (-hessian a L s) (1 / s) := by
  apply (upper_diagonal ha1).of_sub_posSemidef hs.1
  rw [smul_neg, sub_neg_eq_add]
  exact (diagonal_add_smul_hessian_posDef ha hL ⟨hs.1.le, hs.2.le⟩).posSemidef

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear
