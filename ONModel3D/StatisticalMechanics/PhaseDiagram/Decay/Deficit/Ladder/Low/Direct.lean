module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low.Result
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith

/-! Direct sums of the restrictions of a matrix, whose fourth norm is the fourth sum of the
norms, and columns with a random end. See positive/pinch.md, the notation and (1), and
positive/phase.md, the own end of every table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low

open Matrix Finset Schatten

variable {R C τ : Type} [Fintype R] [Fintype C] [DecidableEq C] [Fintype τ] [DecidableEq τ]

/-- The direct sum of the restrictions of a matrix. -/
def direct (P : τ → R → C → Prop) (M : Matrix R C ℝ) : Matrix (R × τ) (C × τ) ℝ :=
  blockDiagonal fun t => keep (P t) M

omit [Fintype R] [Fintype C] [DecidableEq C] [Fintype τ] in
theorem direct_apply (P : τ → R → C → Prop) (M : Matrix R C ℝ) (q : R × τ) (b : C × τ) :
    direct P M q b = if q.2 = b.2 then keep (P b.2) M q.1 b.1 else 0 := by
  rw [direct, blockDiagonal_apply]
  split_ifs with h
  · rw [h]
  · rfl

/-- The fourth power of the norm of a direct sum. -/
theorem norm_block_four (B : τ → Matrix R C ℝ) :
    norm 4 (blockDiagonal B) ^ 4 = ∑ t, norm 4 (B t) ^ 4 := by
  simp only [norm_four_pow]
  have h1 : (blockDiagonal B)ᵀ * blockDiagonal B = blockDiagonal fun t => (B t)ᵀ * B t := by
    rw [blockDiagonal_transpose, ← blockDiagonal_mul]
  rw [h1, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun j _ => ?_
  simp only [blockDiagonal_apply, ite_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [sum_ite_eq]
  simp

theorem direct_four (P : τ → R → C → Prop) (M : Matrix R C ℝ) :
    norm 4 (direct P M) ^ 4 = ∑ t, norm 4 (keep (P t) M) ^ 4 := norm_block_four _

/-- The square norms of the restrictions pay for the direct sum. -/
theorem direct_le_two {P : τ → R → C → Prop} {M : Matrix R C ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∑ t, norm 2 (keep (P t) M) ^ 4 ≤ a^4) : norm 4 (direct P M) ≤ a := by
  refine le_of_pow_le_pow_left₀ four_ne_zero ha ?_
  rw [direct_four]
  exact (sum_le_sum fun t _ => pow_le_pow_left₀ (norm_nonneg 4 _) (norm_four_le_two _) 4).trans h

/-- One restriction is a part of the direct sum. -/
theorem keep_le_direct (P : τ → R → C → Prop) (M : Matrix R C ℝ) (t : τ) :
    norm 4 (keep (P t) M) ≤ norm 4 (direct P M) := by
  refine le_of_pow_le_pow_left₀ four_ne_zero (norm_nonneg 4 _) ?_
  rw [direct_four]
  exact single_le_sum (f := fun t => norm 4 (keep (P t) M) ^ 4)
    (fun _ _ => pow_nonneg (norm_nonneg 4 _) 4) (mem_univ t)

omit [Fintype τ] [DecidableEq τ] in
/-- The direct sum of one restriction. -/
theorem direct_unit (P : R → C → Prop) (M : Matrix R C ℝ) :
    norm 4 (direct (fun _ : Unit => P) M) = norm 4 (keep P M) := by
  refine (pow_left_inj₀ (norm_nonneg 4 _) (norm_nonneg 4 _) four_ne_zero).mp ?_
  rw [direct_four, univ_unique, sum_singleton]

omit [Fintype R] [Fintype C] [DecidableEq C] [Fintype τ] in
theorem direct_add (P : τ → R → C → Prop) (A B : Matrix R C ℝ) :
    direct P (A + B) = direct P A + direct P B := by
  refine Matrix.ext fun q b => ?_
  simp only [direct_apply, Matrix.add_apply, keep, of_apply]
  split_ifs <;> simp

omit [Fintype R] [Fintype C] [DecidableEq C] [Fintype τ] in
theorem direct_neg (P : τ → R → C → Prop) (A : Matrix R C ℝ) : direct P (-A) = -direct P A := by
  refine Matrix.ext fun q b => ?_
  simp only [direct_apply, Matrix.neg_apply, keep, of_apply]
  split_ifs <;> simp

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Columns which repeat the columns of a matrix, with weights of square sum at most one. -/
theorem norm_lift_le {q : ℝ} (hq : 1 < q) (M : Matrix R C ℝ) (c : n → ℝ) (p : n → C)
    (h : ∀ x, ∑ a with p a = x, c a ^ 2 ≤ 1) : norm q (Matrix.of fun x a => c a * M x (p a)) ≤
      norm q M := by
  let E : Matrix C n ℝ := Matrix.of fun x a => if p a = x then c a else 0
  have h1 : (Matrix.of fun x a => c a * M x (p a)) = M * E := by
    refine Matrix.ext fun x a => ?_
    simp only [Matrix.mul_apply, E, of_apply, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring
  have h2 : top E ≤ 1 := by
    rw [top_le_iff zero_le_one, below_iff (posSemidef_transpose_mul _).isHermitian
      (by rw [IsHermitian, conjTranspose_smul, conjTranspose_one, star_trivial])]
    intro z
    rw [dot_transpose_mul, smul_mulVec, one_mulVec, dotProduct_smul, one_pow, one_smul]
    have h3 (x : C) : (E *ᵥ z) x * (E *ᵥ z) x ≤ ∑ a with p a = x, z a * z a := by
      have h4 : (E *ᵥ z) x = ∑ a with p a = x, c a * z a := by
        simp only [mulVec, dotProduct, E, of_apply, ite_mul, zero_mul]
        rw [sum_filter]
      rw [h4, ← sq]
      refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
      simp only [← sq]
      exact mul_le_of_le_one_left (sum_nonneg fun _ _ => sq_nonneg _) (h x)
    refine (sum_le_sum fun x _ => h3 x).trans (le_of_eq ?_)
    exact sum_fiberwise univ p fun a => z a * z a
  rw [h1]
  exact (norm_mul_top_le hq M E).trans (mul_le_of_le_one_right (norm_nonneg q M) h2)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Low
end
