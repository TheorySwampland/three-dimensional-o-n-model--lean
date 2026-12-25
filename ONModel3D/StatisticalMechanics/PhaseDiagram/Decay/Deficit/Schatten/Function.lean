module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Product
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! Functions of a finite symmetric matrix through its spectral decomposition, the
background of positive/dominance.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n] {p : ℝ}

/-- The function `f` of a symmetric matrix. -/
def func {A : Matrix n n ℝ} (hA : A.IsHermitian) (f : ℝ → ℝ) : Matrix n n ℝ :=
  ∑ i, f (hA.eigenvalues i) • vecMulVec (eigenvector hA i) (eigenvector hA i)

variable {A : Matrix n n ℝ} (hA : A.IsHermitian) {f g : ℝ → ℝ}

theorem func_congr (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    func hA f = func hA g := sum_congr rfl fun i _ => by rw [h i]

theorem func_id : func hA (fun x => x) = A := (spectral hA).symm

theorem func_one : func hA (fun _ => 1) = 1 := by
  simp only [func, one_smul, sum_eigenvector]

theorem func_add : func hA f + func hA g = func hA fun x => f x + g x := by
  simp only [func, add_smul, sum_add_distrib]

theorem func_smul (c : ℝ) : c • func hA f = func hA fun x => c * f x := by
  simp only [func, smul_sum, smul_smul]

theorem func_mulVec (i : n) : func hA f *ᵥ eigenvector hA i =
    f (hA.eigenvalues i) • eigenvector hA i := by
  rw [func, sum_mulVec, sum_eq_single i]
  · rw [smul_mulVec, vecMulVec_mulVec, eigenvector_dot, ite_eq_left rfl, MulOpposite.op_one,
      one_smul]
  · intro j _ hj
    rw [smul_mulVec, vecMulVec_mulVec, eigenvector_dot, ite_eq_right hj, MulOpposite.op_zero,
      zero_smul, smul_zero]
  · simp

theorem func_mul : func hA f * func hA g = func hA fun x => f x * g x := by
  conv_lhs => rw [func.eq_def hA g, Matrix.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_smul, mul_vecMulVec, func_mulVec, smul_vecMulVec, smul_smul, mul_comm]

theorem func_transpose : (func hA f)ᵀ = func hA f := by
  rw [func, transpose_sum]
  exact sum_congr rfl fun i _ => by rw [transpose_smul, transpose_vecMulVec]

theorem func_isHermitian : (func hA f).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, func_transpose]

theorem dot_func (x : n → ℝ) : x ⬝ᵥ func hA f *ᵥ x =
    ∑ i, f (hA.eigenvalues i) * (eigenvector hA i ⬝ᵥ x)^2 := by
  rw [func, sum_mulVec, dotProduct_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, dotProduct_smul, vecMulVec_mulVec, dotProduct_smul, dotProduct_comm x]
  simp only [smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, sq]

theorem func_posSemidef (h : ∀ i, 0 ≤ f (hA.eigenvalues i)) : (func hA f).PosSemidef :=
  posSemidef_iff.mpr ⟨func_isHermitian hA, fun x => by
    rw [dot_func]
    exact sum_nonneg fun i _ => mul_nonneg (h i) (sq_nonneg _)⟩

theorem norm_func_rpow (hp : 1 ≤ p) (h : ∀ i, 0 ≤ f (hA.eigenvalues i)) :
    norm p (func hA f) ^ p = ∑ i, f (hA.eigenvalues i) ^ p := by
  refine norm_rpow_eq hp (bessel_eigenvector hA) (bessel_eigenvector hA) h rfl fun i => ?_
  rw [func_mulVec, dotProduct_smul, eigenvector_dot, ite_eq_left rfl, smul_eq_mul, mul_one]

/-- The square root. -/
theorem exists_root (h : A.PosSemidef) : ∃ W : Matrix n n ℝ, W.PosSemidef ∧ W * W = A := by
  refine ⟨func h.isHermitian Real.sqrt, func_posSemidef _ fun i => Real.sqrt_nonneg _, ?_⟩
  rw [func_mul]
  conv_rhs => rw [← func_id h.isHermitian]
  exact func_congr _ fun i => Real.mul_self_sqrt (h.eigenvalues_nonneg i)

omit [Fintype n] [DecidableEq n] in
theorem posSemidef_transpose {A : Matrix n n ℝ} (h : A.PosSemidef) : Aᵀ = A := by
  have h1 := h.isHermitian
  rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at h1

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
