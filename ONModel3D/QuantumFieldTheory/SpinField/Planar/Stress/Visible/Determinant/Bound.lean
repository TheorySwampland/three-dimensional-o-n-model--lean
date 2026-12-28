module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# A determinant bound for bounded rows

The exponential tangent controls the product of the nonnegative
eigenvalues of the normalized Gram matrix. The estimate includes
zero rows and the empty minor.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant

open Matrix Real
open scoped BigOperators

variable {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ}

private theorem unit_gram (h : M.PosSemidef) (ht : M.trace ≤ k) : M.det ≤ 1 := by
  let x := h.isHermitian.eigenvalues
  have hx (i) : 0 ≤ x i := h.eigenvalues_nonneg i
  rw [h.isHermitian.trace_eq_sum_eigenvalues] at ht
  rw [h.isHermitian.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq] at ht ⊢
  have hu (i) : x i ≤ exp (x i - 1) := by
    simpa only [sub_add_cancel] using Real.add_one_le_exp (x i - 1)
  refine (Finset.prod_le_prod₀ (fun i _ => hx i) (fun i _ => hu i)).trans ?_
  rw [← Real.exp_sum, Real.exp_le_one_iff, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_nonpos]
  exact ht

theorem unit_det_sq (hM : ∀ i j, |M i j| ≤ 1) : M.det ^ 2 ≤ (k : ℝ)^k := by
  by_cases hk : k = 0
  · subst k
    simp [Matrix.det_isEmpty]
  have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  let G := M * Mᴴ
  have ht : G.trace ≤ (k:ℝ) * k := by
    have hdiag (i : Fin k) : G i i ≤ k := by
      change (M * Mᴴ) i i ≤ _
      rw [Matrix.mul_apply]
      refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => (1:ℝ))
        (fun j _ => ?_)).trans_eq (by simp)
      rw [Matrix.conjTranspose_apply, star_trivial, ← sq, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (hM i j)
    exact (Finset.sum_le_sum (s := Finset.univ) fun i _ => hdiag i).trans_eq (by simp)
  have hg := (Matrix.posSemidef_self_mul_conjTranspose M).smul (inv_nonneg.mpr hk'.le)
  have h := unit_gram hg (by
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_le_iff₀ hk']
    exact ht)
  rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_conjTranspose, star_trivial,
    inv_pow, inv_mul_le_iff₀ (pow_pos hk' _), mul_one, ← sq] at h
  exact h

/-- The alternating sum of a matrix in the unit cube has square at
most exp(k) times k!. -/
theorem unit_det (hM : ∀ i j, |M i j| ≤ 1) :
    |M.det| ≤ (√(exp 1))^k * √(k.factorial : ℝ) := by
  have hb : (k : ℝ)^k ≤ (exp 1)^k * k.factorial := by
    have ht := Real.pow_div_factorial_le_exp (k:ℝ) (Nat.cast_nonneg k) k
    rw [← Real.exp_natCast_mul, mul_one, ← div_le_iff₀ (by positivity)]
    exact ht
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, pow_right_comm, Real.sq_sqrt (Real.exp_pos _).le,
    Real.sq_sqrt (Nat.cast_nonneg _)]
  exact (unit_det_sq hM).trans hb

theorem det_le {B : Fin k → ℝ} (hb : ∀ i, 0 ≤ B i)
    (hm : ∀ i j, |M i j| ≤ B i) :
    |M.det| ≤ (∏ i, B i) * ((√(exp 1))^k * √(k.factorial : ℝ)) := by
  let N := Matrix.of fun i j => M i j / B i
  have he : M = Matrix.of (fun i j => B i * N i j) := by
    ext i j
    change M i j = B i * (M i j / B i)
    rcases (hb i).eq_or_lt with hi|hi
    · have hz := abs_nonpos_iff.mp ((hm i j).trans hi.ge)
      rw [hz, zero_div, mul_zero]
    exact (mul_div_cancel₀ _ hi.ne').symm
  have hx : ∀ i j, |N i j| ≤ 1 := by
    intro i j
    rw [show N i j = M i j / B i from rfl, abs_div, abs_of_nonneg (hb i)]
    rcases (hb i).eq_or_lt with hi|hi
    · rw [← hi, div_zero]
      exact zero_le_one
    exact (div_le_one hi).mpr (hm i j)
  have hp : 0 ≤ ∏ i, B i := Finset.prod_nonneg (fun i _ => hb i)
  rw [he, Matrix.det_mul_column, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (unit_det hx) hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Visible.Determinant
end
