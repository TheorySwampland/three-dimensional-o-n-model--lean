module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Product
public import Mathlib.Data.Matrix.Block
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Order.Chebyshev

/-! The Schur test and the matrices which gather the values of a table at several
rearrangements of its slots, the map from the split space in positive/insert.md, the
section on symmetrization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert

open Matrix Finset Schatten

variable {m n Q Z W : Type} [Fintype m] [Fintype n] [DecidableEq n]

theorem top_le_of_quadratic {A : Matrix m n ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : n → ℝ, (A *ᵥ x) ⬝ᵥ (A *ᵥ x) ≤ c^2 * (x ⬝ᵥ x)) : top A ≤ c := by
  rw [top_le_iff hc, below_iff (posSemidef_transpose_mul _).isHermitian
    (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
  intro x
  rw [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul]
  exact h x

/-- The Schur test. -/
theorem top_schur {A : Matrix m n ℝ} {r c : ℝ} (hr0 : 0 ≤ r) (hc0 : 0 ≤ c)
    (hr : ∀ i, ∑ j, |A i j| ≤ r) (hc : ∀ j, ∑ i, |A i j| ≤ c) : top A ≤ √(r*c) := by
  refine top_le_of_quadratic (Real.sqrt_nonneg _) fun x => ?_
  rw [Real.sq_sqrt (mul_nonneg hr0 hc0)]
  have h1 (i : m) : (A *ᵥ x) i * (A *ᵥ x) i ≤ r * ∑ j, |A i j| * x j^2 := by
    have h2 := sum_mul_sq_le_sq_mul_sq univ (fun j => √|A i j|) fun j => √|A i j| * |x j|
    have h3 : |(A *ᵥ x) i| ≤ ∑ j, √|A i j| * (√|A i j| * |x j|) := by
      refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun j _ => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _), abs_mul]
    simp only [mul_pow, Real.sq_sqrt (abs_nonneg _), sq_abs] at h2
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, sq] at h4
    refine (h4.trans h2).trans (mul_le_mul_of_nonneg_right (hr i) ?_)
    exact sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  calc ∑ i, (A *ᵥ x) i * (A *ᵥ x) i ≤ ∑ i, r * ∑ j, |A i j| * x j^2 := sum_le_sum fun i _ => h1 i
    _ = r * ∑ j, (∑ i, |A i j|) * x j^2 := by
        rw [← mul_sum, sum_comm]
        exact congrArg (r * ·) (sum_congr rfl fun j _ => (sum_mul _ _ _).symm)
    _ ≤ r * ∑ j, c * x j^2 := mul_le_mul_of_nonneg_left (sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)) hr0
    _ = r * c * (x ⬝ᵥ x) := by
        rw [← mul_sum, mul_assoc]
        simp only [dotProduct, sq]

variable [Fintype Q] [Fintype Z] [Fintype W] [DecidableEq W]

/-- The matrix which sums the values at the rearrangements `β q` with coefficients. -/
def gather (β : Q → Z ≃ W) (θ : Z → Q → ℝ) : Matrix Z W ℝ :=
  Matrix.of fun z w => ∑ q, if β q z = w then θ z q else 0

omit [Fintype Z] in
theorem gather_apply (β : Q → Z ≃ W) (θ : Z → Q → ℝ) (f : W → ℝ) (z : Z) :
    ∑ w, gather β θ z w * f w = ∑ q, θ z q * f (β q z) := by
  simp only [gather, Matrix.of_apply, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [sum_eq_single (β q z)]
  · rw [ite_eq_left rfl]
  · intro w _ hw
    rw [ite_eq_right (Ne.symm hw), zero_mul]
  · simp

/-- The norm of a gathering matrix: the rows are bounded by the sum of the coefficients, the
columns by the sum of the coefficients at the preimages. -/
theorem top_gather {β : Q → Z ≃ W} {θ : Z → Q → ℝ} {r c : ℝ} (hr0 : 0 ≤ r) (hc0 : 0 ≤ c)
    (hr : ∀ z, ∑ q, |θ z q| ≤ r) (hc : ∀ w, ∑ q, |θ ((β q).symm w) q| ≤ c) :
    top (gather β θ) ≤ √(r*c) := by
  classical
  refine top_schur hr0 hc0 (fun z => ?_) fun w => ?_
  · refine le_trans ?_ (hr z)
    calc ∑ w, |gather β θ z w| ≤ ∑ w, ∑ q, if β q z = w then |θ z q| else 0 :=
          sum_le_sum fun w _ => (abs_sum_le_sum_abs _ _).trans_eq
            (sum_congr rfl fun q _ => by split_ifs <;> simp)
      _ = ∑ q, |θ z q| := by
          rw [sum_comm]
          exact sum_congr rfl fun q _ => by rw [sum_ite_eq]; simp
  · refine le_trans ?_ (hc w)
    calc ∑ z, |gather β θ z w| ≤ ∑ z, ∑ q, if β q z = w then |θ z q| else 0 :=
          sum_le_sum fun z _ => (abs_sum_le_sum_abs _ _).trans_eq
            (sum_congr rfl fun q _ => by split_ifs <;> simp)
      _ = ∑ q, |θ ((β q).symm w) q| := by
          rw [sum_comm]
          refine sum_congr rfl fun q _ => ?_
          rw [sum_eq_single ((β q).symm w)]
          · rw [ite_eq_left ((β q).apply_symm_apply w)]
          · intro z _ hz
            exact ite_eq_right fun h => hz (by rw [← h, Equiv.symm_apply_apply])
          · simp

/-- The norm of a direct sum. -/
theorem top_blockDiagonal'_le {o : Type} [Fintype o] [DecidableEq o] {m' n' : o → Type}
    [∀ i, Fintype (m' i)] [∀ i, Fintype (n' i)] [∀ i, DecidableEq (n' i)]
    {M : ∀ i, Matrix (m' i) (n' i) ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, top (M i) ≤ c) :
    top (blockDiagonal' M) ≤ c := by
  refine top_le_of_quadratic hc fun x => ?_
  have h1 (k : o) (i : m' k) : (blockDiagonal' M *ᵥ x) ⟨k,i⟩ = (M k *ᵥ fun j => x ⟨k,j⟩) i := by
    simp only [mulVec, dotProduct, Fintype.sum_sigma]
    rw [sum_eq_single k]
    · simp only [blockDiagonal'_apply_eq]
    · intro k' _ hk
      exact sum_eq_zero fun j _ => by rw [blockDiagonal'_apply_ne _ _ _ (Ne.symm hk), zero_mul]
    · simp
  simp only [dotProduct, Fintype.sum_sigma, h1]
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  refine (mulVec_dot_le (M k) fun j => x ⟨k,j⟩).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (top_nonneg _) (h k) 2)
    (dotProduct_self_nonneg' _)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Insert
end
