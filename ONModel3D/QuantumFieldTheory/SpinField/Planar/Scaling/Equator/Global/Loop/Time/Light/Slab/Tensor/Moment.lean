module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Trace Cauchy–Schwarz for paired finite matrix tables -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab

open Matrix
open scoped Kronecker ComplexConjugate

universe u v w

variable {I : Type u} {J : Type v} {S : Type w} [Fintype I] [Fintype J] [Fintype S]

/-- Pair two tables by summing the Kronecker products at common indices. -/
def tensorSum (M : S → Matrix I I ℂ) (N : S → Matrix J J ℂ) : Matrix (I × J) (I × J) ℂ :=
  ∑ a, M a ⊗ₖ N a

private theorem tensorSum_mul (M P : S → Matrix I I ℂ) (N Q : S → Matrix J J ℂ) :
    tensorSum M N * tensorSum P Q = tensorSum
      (fun a : S × S => M a.1 * P a.2) (fun a => N a.1 * Q a.2) := by
  simp only [tensorSum, Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type,
    ← Matrix.mul_kronecker_mul]
  rw [Finset.sum_comm]

private theorem tensorSum_gram (M : S → Matrix I I ℂ) (N : S → Matrix J J ℂ) :
    (tensorSum M N)ᴴ * tensorSum M N = tensorSum
      (fun a : S × S => (M a.1)ᴴ * M a.2) (fun a => (N a.1)ᴴ * N a.2) := by
  have hadj : (tensorSum M N)ᴴ = tensorSum (fun a => (M a)ᴴ) (fun a => (N a)ᴴ) := by
    simp only [tensorSum, Matrix.conjTranspose_sum, Matrix.conjTranspose_kronecker]
  rw [hadj, tensorSum_mul]

private theorem trace_tensor_cauchy (M : S → Matrix I I ℂ) (N : S → Matrix J J ℂ) :
    ‖(tensorSum M N).trace‖ ^ 2 ≤
      (tensorSum M (fun a => (M a).map (starRingEnd ℂ))).trace.re *
        (tensorSum N (fun a => (N a).map (starRingEnd ℂ))).trace.re := by
  simp only [tensorSum, trace_sum, trace_kronecker, ← AddMonoidHom.map_trace (starRingEnd ℂ),
    Complex.re_sum, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  calc
    _ ≤ (∑ a, ‖(M a).trace * (N a).trace‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ = (∑ a, ‖(M a).trace‖ * ‖(N a).trace‖) ^ 2 := by simp only [norm_mul]
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq _ _ _

variable [DecidableEq I] [DecidableEq J]

private theorem trace_power_cauchy (k : ℕ) :
    ∀ {S : Type w} [Fintype S] (M : S → Matrix I I ℂ) (N : S → Matrix J J ℂ),
      ‖((tensorSum M N)^(2^k)).trace‖ ^ 2 ≤
        ((tensorSum M (fun a => (M a).map (starRingEnd ℂ)))^(2^k)).trace.re *
          ((tensorSum N (fun a => (N a).map (starRingEnd ℂ)))^(2^k)).trace.re := by
  induction k with
  | zero =>
    intro S _ M N
    simpa only [pow_zero, pow_one] using trace_tensor_cauchy M N
  | succ k ih =>
    intro S _ M N
    rw [show (2 : ℕ)^(k+1) = 2 * 2^k by exact pow_succ' 2 k]
    simp only [pow_mul, pow_two, tensorSum_mul]
    simpa only [Matrix.map_mul, pow_two] using
      ih (fun a : S × S => M a.1 * M a.2) (fun a => N a.1 * N a.2)

/-- A trace moment of the mixed Gram matrix is bounded by the two
conjugate-paired Gram moments. -/
theorem trace_gram_cauchy (k : ℕ) (M : S → Matrix I I ℂ) (N : S → Matrix J J ℂ) :
    let A := tensorSum M N
    let B := tensorSum M (fun a => (M a).map (starRingEnd ℂ))
    let C := tensorSum N (fun a => (N a).map (starRingEnd ℂ))
    ‖((Aᴴ * A)^(2^k)).trace‖ ^ 2 ≤
      ((Bᴴ * B)^(2^k)).trace.re * ((Cᴴ * C)^(2^k)).trace.re := by
  dsimp only
  simp only [tensorSum_gram]
  have hM : (fun a : S × S => ((M a.1)ᴴ * M a.2).map (starRingEnd ℂ)) =
      (fun a => ((M a.1).map (starRingEnd ℂ))ᴴ * (M a.2).map (starRingEnd ℂ)) := by
    funext a
    rw [Matrix.map_mul]
    rfl
  have hN : (fun a : S × S => ((N a.1)ᴴ * N a.2).map (starRingEnd ℂ)) =
      (fun a => ((N a.1).map (starRingEnd ℂ))ᴴ * (N a.2).map (starRingEnd ℂ)) := by
    funext a
    rw [Matrix.map_mul]
    rfl
  rw [← hM, ← hN]
  exact trace_power_cauchy k (fun a : S × S => (M a.1)ᴴ * M a.2) (fun a => (N a.1)ᴴ * N a.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Slab
end
