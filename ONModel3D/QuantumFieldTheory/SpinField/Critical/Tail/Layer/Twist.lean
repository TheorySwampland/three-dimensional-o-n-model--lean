module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer.Matrix
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! The perturbation on one block in continuity/tail.md. Its coefficient
bound is unchanged by padding the two polynomial coefficient vectors
with zeroes when the expansion is enlarged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Matrix
open scoped Matrix.Norms.L2Operator
open scoped Topology InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I]

def size (a : I → ℝ) : ℝ := ∑ i, a i ^ 2

omit [DecidableEq I] in
theorem size_nonneg (a : I → ℝ) : 0 ≤ size a :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

def skew (a b : I → ℝ) : Matrix I I ℝ := vecMulVec a b - vecMulVec b a

def twist (a b : I → ℝ) (t : ℝ) : Matrix I I ℝ := 1 + t • skew a b

omit [Fintype I] [DecidableEq I] in
theorem skew_apply (a b : I → ℝ) (i j : I) :
    skew a b i j = a i * b j - b i * a j := rfl

omit [Fintype I] [DecidableEq I] in
theorem skew_transpose (a b : I → ℝ) : (skew a b)ᵀ = -skew a b := by
  ext i j
  change a j * b i - b j * a i = -(a i * b j - b i * a j)
  ring

theorem skew_norm (a b : I → ℝ) : ‖skew a b‖^2 ≤ 4 * size a * size b := by
  refine (norm_sq_le_entries _).trans ?_
  calc
    _ ≤ ∑ i, ∑ j, (2 * a i ^ 2 * b j ^ 2 + 2 * b i ^ 2 * a j ^ 2) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [skew_apply]
      nlinarith only [sq_nonneg (a i*b j + b i*a j)]
    _ = _ := by
      simp only [size,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul]
      ring

omit [DecidableEq I] in
theorem skew_pair (a b x y : I → ℝ) :
    x ⬝ᵥ (skew a b *ᵥ y) = (x ⬝ᵥ a) * (y ⬝ᵥ b) - (x ⬝ᵥ b) * (y ⬝ᵥ a) := by
  rw [skew,sub_mulVec,dotProduct_sub,vecMulVec_mulVec,vecMulVec_mulVec,dotProduct_comm y b,
    dotProduct_comm y a]
  have h (z : I → ℝ) (c : ℝ) : x ⬝ᵥ (MulOpposite.op c • z) = (x ⬝ᵥ z) * c := by
    change (∑ i, x i * (z i * c)) = (∑ i, x i * z i) * c
    simp only [Finset.sum_mul,mul_assoc]
  rw [h,h]

theorem twist_pair (a b : I → ℝ) (t : ℝ) (x y : I → ℝ) :
    x ⬝ᵥ (twist a b t *ᵥ y) =
      x ⬝ᵥ y + t * ((x ⬝ᵥ a) * (y ⬝ᵥ b) - (x ⬝ᵥ b) * (y ⬝ᵥ a)) := by
  rw [twist,add_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul,skew_pair]

theorem twist_norm (a b : I → ℝ) (t : ℝ) : ‖twist a b t‖ ≤ Real.exp (2 * size a * size b * t^2) := by
  apply norm_le_of_square _ (Real.exp_pos _).le
  intro x
  have h0 : ∑ i, x i * (skew a b *ᵥ x) i = 0 := by
    change x ⬝ᵥ (skew a b *ᵥ x) = 0
    rw [skew_pair,mul_comm,sub_self]
  have he : ∑ i, (twist a b t *ᵥ x) i ^ 2 =
      size x + t^2 * ∑ i, (skew a b *ᵥ x) i ^ 2 := by
    rw [twist,add_mulVec,one_mulVec,smul_mulVec]
    calc
      _ = ∑ i, (x i ^ 2 + (2*t)*(x i * (skew a b *ᵥ x) i) + t^2 * (skew a b *ᵥ x) i ^ 2) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
        ring
      _ = _ := by simp only [size,Finset.sum_add_distrib,← Finset.mul_sum,h0,mul_zero,add_zero]
  rw [he]
  have hx : 0 ≤ ∑ i, (x i)^2 := size_nonneg x
  have hq := (square_le (skew a b) x).trans (mul_le_mul_of_nonneg_right (skew_norm a b) hx)
  refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hq (sq_nonneg t))) ?_
  rw [pow_two (Real.exp _),← Real.exp_add]
  unfold size
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) hx)
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
