module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Eval.Coeff
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Algebra.Star.BigOperators

/-! # Errors from displacing one endpoint in each ordering of a transfer word -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency

open Filter Complex Metric Set
open scoped Topology

open Polynomial

def reflected (P : Polynomial ℂ) : Polynomial ℂ := P.map (starRingEnd ℂ)

theorem reflected_coeff (P : Polynomial ℂ) (j : ℕ) :
    (reflected P).coeff j = star (P.coeff j) := by
  rw [reflected,coeff_map,starRingEnd_apply]

theorem reflected_real (P : Polynomial ℂ) (x : ℝ) :
    (reflected P).eval (x:ℂ) = star (P.eval (x:ℂ)) := by
  have h := eval₂_at_apply (p := P) (starRingEnd ℂ) (x:ℂ)
  rw [reflected,eval_map]
  rw [show starRingEnd ℂ (x:ℂ) = x from Complex.conj_ofReal x] at h
  exact h

variable {R S : Type*} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]

def leftError (P : Polynomial ℂ) (N L : ℕ) (A X : R) : R :=
  ∑ j ∈ Finset.range (N+1), P.coeff j • ((A^(L-j) - A^L) * X * A^j)

def rightError (P : Polynomial ℂ) (N L : ℕ) (A X : R) : R :=
  ∑ j ∈ Finset.range (N+1), P.coeff j • (A^j * X * (A^(L-j) - A^L))

theorem map_leftError (P : Polynomial ℂ) (N L : ℕ) (A X : R) (f : R →ₐ[ℂ] S) :
    f (leftError P N L A X) = leftError P N L (f A) (f X) := by
  simp only [leftError,map_sum,map_smul,map_mul,map_sub,map_pow]

theorem star_leftError [StarRing R] [StarModule ℂ R] (P : Polynomial ℂ)
    (N L : ℕ) {A : R} (hA : star A = A) (X : R) :
    star (leftError (reflected P) N L A (star X)) = rightError P N L A X := by
  simp only [leftError,rightError,star_sum,star_smul,reflected_coeff,star_star,star_mul,
    star_pow,star_sub,hA,mul_assoc]

theorem leftError_eq (P : Polynomial ℂ) {N : ℕ} (hP : P.natDegree ≤ N)
    (L : ℕ) (A X : R) :
    leftError P N L A X = (∑ j ∈ Finset.range (N+1), P.coeff j • (A^(L-j) * X * A^j))
      - A^L * X * aeval A P := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP),Finset.mul_sum,← Finset.sum_sub_distrib]
  simp only [leftError,sub_mul,smul_sub,mul_smul_comm]

theorem rightError_eq (P : Polynomial ℂ) {N : ℕ} (hP : P.natDegree ≤ N)
    (L : ℕ) (A X : R) :
    rightError P N L A X = (∑ j ∈ Finset.range (N+1), P.coeff j • (A^j * X * A^(L-j)))
      - aeval A P * X * A^L := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hP),Finset.sum_mul,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  simp only [rightError,mul_sub,smul_sub,smul_mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Frequency
end
