module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! Trace estimates for the layer transfer matrix, continuity/tail.md.
For the dyadic lengths of our tori the lower bound follows by repeated
squaring of the real symmetric Gram matrix and Cauchy-Schwarz. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer

open Matrix
open scoped Matrix.Norms.L2Operator
open scoped Topology InnerProductSpace

variable {I : Type} [Fintype I] [DecidableEq I]

theorem norm_le_of_square (A : Matrix I I ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : I → ℝ, (∑ i, (A *ᵥ x) i ^ 2) ≤ c^2 * ∑ i, (x i)^2) :
    ‖A‖ ≤ c := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Matrix.ofLp_toEuclideanCLM]
  exact h x.ofLp

theorem square_le (A : Matrix I I ℝ) (x : I → ℝ) :
    (∑ i, (A *ᵥ x) i ^ 2) ≤ ‖A‖^2 * ∑ i, (x i)^2 := by
  have h := (toEuclideanCLM (n := I) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 x)
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h
  rw [mul_pow,EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,
    Matrix.ofLp_toEuclideanCLM,← Matrix.cstar_norm_def] at hs
  exact hs

theorem norm_sq_le_entries (A : Matrix I I ℝ) :
    ‖A‖^2 ≤ ∑ i, ∑ j, A i j ^ 2 := by
  have hp : 0 ≤ ∑ i, ∑ j, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (Real.le_sqrt (norm_nonneg A) hp).mp (norm_le_of_square A (by positivity) ?_)
  intro x
  rw [Real.sq_sqrt hp,Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq _ (A i) x

theorem trace_bound (A : Matrix I I ℝ) : |A.trace| ≤ Fintype.card I * ‖A‖ := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have he (i : I) : |A i i| ≤ ‖A‖ := by
    have h := (toEuclideanCLM (n := I) (𝕜 := ℝ) A).le_opNorm (WithLp.toLp 2 (Pi.single i (1:ℝ)))
    have hi := (PiLp.norm_apply_le _ i).trans h
    rw [Matrix.ofLp_toEuclideanCLM,← Matrix.cstar_norm_def] at hi
    simpa only [WithLp.ofLp_toLp,Matrix.mulVec_single_one,Matrix.col_apply,
      Real.norm_eq_abs,PiLp.toLp_single,PiLp.norm_single,norm_one,mul_one] using hi
  simpa only [Matrix.diag_apply,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i)

theorem norm_dyadic {B : Matrix I I ℝ} (hb : B.IsSymm) (k : ℕ) :
    ‖B^(2^k)‖ = ‖B‖^(2^k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (B^(2^k))
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,(hb.pow _).eq,ih] at h
    rw [pow_succ,pow_mul,pow_mul,pow_two,pow_two]
    exact h

theorem trace_dyadic_lower {B : Matrix I I ℝ} (hb : B.IsSymm) (k : ℕ) :
    ‖B‖^(2^(k+1)) ≤ (B^(2^(k+1))).trace := by
  rw [pow_succ,pow_mul,pow_mul,← norm_dyadic hb k,pow_two (B ^ _)]
  refine (norm_sq_le_entries _).trans_eq ?_
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [(hb.pow _).apply i j,pow_two]

theorem trace_transfer {B : Matrix I I ℝ} (hb : B.IsSymm) (T : Matrix I I ℝ) (k : ℕ) :
    |((B*T)^(2^(k+1))).trace| ≤
      Fintype.card I * ‖T‖^(2^(k+1)) * (B^(2^(k+1))).trace := by
  refine (trace_bound _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_pow_le' _ (by positivity : 0 < (2:ℕ)^(k+1))).trans
    (pow_le_pow_left₀ (norm_nonneg _) (norm_mul_le B T) _)) (by positivity)).trans ?_
  rw [mul_pow,mul_comm (‖B‖^_),← mul_assoc]
  exact mul_le_mul_of_nonneg_left (trace_dyadic_lower hb _) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Tail.Layer
end
