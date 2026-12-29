module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular.Spectrum
import Mathlib.Tactic.Ring

/-! The spectral coordinates of the two tested time ends. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends

open Matrix
open Optimize (D)
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

open UniqueCFT.Entropy.SSA (Resolution)

variable {I : Type} [Fintype I] [DecidableEq I] {T Z : Matrix (D I) (D I) ℝ}
  (d : Resolution T)

def endpoint (i : D I) : Matrix I I ℝ := Matrix.of fun r c => d.U (r,c) i

theorem endpoint_unit (i : D I) : ((endpoint d i)ᵀ * endpoint d i).trace = 1 := by
  have h := congrArg (fun A : Matrix (D I) (D I) ℝ => A i i) d.left
  change (d.Uᵀ * d.U) i i = (1 : Matrix (D I) (D I) ℝ) i i at h
  simp only [Matrix.mul_apply,Matrix.transpose_apply,one_apply_eq,Fintype.sum_prod_type] at h
  simp only [endpoint,Matrix.trace,diag_apply,Matrix.mul_apply,Matrix.transpose_apply,of_apply]
  rw [Finset.sum_comm]
  exact h

def coordinate (Z : Matrix (D I) (D I) ℝ) := d.Uᵀ * Z * d.U

theorem coordinate_bound (hz : Z ∈ ball I) (i j : D I) : |coordinate d Z i j| ≤ 1 := by
  let Y := coordinate d Z
  have he : (Yᵀ*Y).trace = (Zᵀ*Z).trace := by
    dsimp only [Y,coordinate]
    rw [transpose_mul,transpose_mul,transpose_transpose]
    have hu (A : Matrix (D I) (D I) ℝ) : d.U * (d.Uᵀ * A) = A := by
      rw [← mul_assoc,d.right,one_mul]
    simp only [mul_assoc,hu]
    rw [← mul_assoc Zᵀ Z,← mul_assoc,trace_mul_cycle,d.right,one_mul]
  have h₁ : (Y i j)^2 ≤ (Yᵀ*Y) j j := by
    rw [Matrix.mul_apply]
    simpa only [transpose_apply,pow_two] using Finset.single_le_sum
      (f := fun k => (Y k j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have ht : 0 ≤ Yᵀ*Y := by
    rw [← conjTranspose_eq_transpose_of_trivial Y]
    exact (posSemidef_conjTranspose_mul_self Y).nonneg
  have h₂ : (Yᵀ*Y) j j ≤ (Yᵀ*Y).trace :=
    Finset.single_le_sum (f := fun k => (Yᵀ*Y) k k) (fun _ _ =>
      ht.posSemidef.diag_nonneg) (Finset.mem_univ j)
  apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
  rw [sq_abs,one_pow]
  exact (h₁.trans h₂).trans (he.le.trans hz.2)

theorem spectral_pair (Z : Matrix (D I) (D I) ℝ) (m : ℕ) :
    T^m * Z * T^m =
      d.U * (diagonal (fun i => d.val i ^ m) * coordinate d Z *
        diagonal (fun i => d.val i ^ m)) * d.Uᵀ := by
  have hp : T^m = d.U * diagonal (fun i => d.val i ^ m) * d.Uᵀ := by
    ext i j
    rw [Heat.Board.entry_power d,Matrix.mul_apply]
    simp only [Matrix.mul_diagonal,Matrix.transpose_apply]
  rw [hp,coordinate]
  simp only [mul_assoc]

/-- Each coefficient is a product of two heat eigenvalues and a single
entry of the rotated Hilbert--Schmidt test. -/
theorem expansion (Z : Matrix (D I) (D I) ℝ) (a : ℕ) :
    reshuffle (T^(2*a)*Z*T^(2*a)) =
      ∑ i, ∑ j, ((d.val i^a * d.val j^a)^2 * coordinate d Z i j) •
        (endpoint d i ⊗ₖ endpoint d j) := by
  rw [spectral_pair d]
  ext ⟨r,s⟩ ⟨u,v⟩
  rw [reshuffle_apply,Matrix.mul_apply]
  simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,kronecker_apply,endpoint,of_apply,
    Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Nat.mul_comm 2 a,pow_mul,pow_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint.Ends
end
