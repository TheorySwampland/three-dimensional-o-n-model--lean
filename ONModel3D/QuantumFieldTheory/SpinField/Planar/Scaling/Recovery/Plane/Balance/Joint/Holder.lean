module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Rect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Gram
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Transport.Gram
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Rectangle
import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Trace
import Mathlib.Tactic.NormNum

/-! Hilbert–Schmidt Cauchy–Schwarz controls the trace norm of a rectangular sandwich. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix StatisticalMechanics.PhaseDiagram.Decay.Deficit
open StatisticalMechanics.Cylinder.Cyclic (euclidean_sq)
open scoped MatrixOrder Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

omit [DecidableEq I] in
private theorem norm_two_sq_trace (X : Matrix I J ℝ) :
    Schatten.norm 2 X ^ 2 = (Xᵀ * X).trace := by
  rw [Schatten.norm_two_sq, Schatten.trace_transpose_mul_eq, Fintype.sum_prod_type,
    Finset.sum_comm]
  simp only [pow_two]

omit [DecidableEq I] in
private theorem norm_two_le_one {X : Matrix I J ℝ} (hX : (Xᵀ * X).trace ≤ 1) :
    Schatten.norm 2 X ≤ 1 := by
  apply (sq_le_sq₀ (Schatten.norm_nonneg _ _) zero_le_one).mp
  simpa only [norm_two_sq_trace, one_pow] using hX

private theorem norm_four_sqrt_le_one {A : Matrix I I ℝ} (hA : 0 ≤ A)
    (h₂ : (Aᵀ * A).trace ≤ 1) : Schatten.norm 4 (CFC.sqrt A) ≤ 1 := by
  have h := Schatten.norm_transpose_mul_self (p := 2) (by norm_num) (CFC.sqrt A)
  rw [sqrt_symmetric, CFC.sqrt_mul_sqrt_self _ hA] at h
  apply (sq_le_sq₀ (Schatten.norm_nonneg _ _) zero_le_one).mp
  simpa only [show (2 : ℝ) * 2 = 4 by norm_num, one_pow] using
    h.symm.le.trans (norm_two_le_one h₂)

omit [DecidableEq J] in
private theorem top_le_one {Z : Matrix J I ℝ} (hZ : ‖Z‖ ≤ 1) : Schatten.top Z ≤ 1 := by
  apply Schatten.top_le_of_dot zero_le_one
  intro x
  have h := pow_le_pow_left₀ (norm_nonneg _)
    (Z.l2_opNorm_mulVec ((EuclideanSpace.equiv I ℝ).symm x)) 2
  rw [mul_pow, euclidean_sq, euclidean_sq] at h
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg Z) hZ 2)
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)))

/-- The trace against any rectangular contraction is bounded by one. -/
theorem sandwich_trace_le_one {A : Matrix I I ℝ} {B : Matrix J J ℝ} {X : Matrix I J ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h₂A : (Aᵀ * A).trace ≤ 1) (h₂B : (Bᵀ * B).trace ≤ 1)
    (h₂X : (Xᵀ * X).trace ≤ 1) (Z : Matrix J I ℝ) (hZ : ‖Z‖ ≤ 1) :
    |(CFC.sqrt A * X * CFC.sqrt B * Z).trace| ≤ 1 := by
  let Y := CFC.sqrt B * Z * CFC.sqrt A
  have hA₄ := norm_four_sqrt_le_one hA h₂A
  have hB₄ := norm_four_sqrt_le_one hB h₂B
  have hleft : Schatten.norm 4 (CFC.sqrt B * Z) ≤ 1 :=
    (Schatten.norm_mul_top_le (p := 4) (by norm_num) _ _).trans
      ((mul_le_of_le_one_right (Schatten.norm_nonneg _ _) (top_le_one hZ)).trans hB₄)
  have hY : Schatten.norm 2 Y ≤ 1 :=
    (Schatten.norm_mul_le (p := 4) (q := 4) (r := 2) (by norm_num) (by norm_num)
      (by norm_num) _ _).trans ((mul_le_of_le_one_right (Schatten.norm_nonneg _ _) hA₄).trans hleft)
  have h₂Y : (Yᵀ * Y).trace ≤ 1 := by
    rw [← norm_two_sq_trace]
    simpa only [one_pow] using pow_le_pow_left₀ (Schatten.norm_nonneg _ _) hY 2
  have htrace := Schatten.trace_transpose_mul_sq_le Xᵀ Y
  rw [transpose_transpose, trace_mul_comm X Xᵀ] at htrace
  have hsq : (X * Y).trace ^ 2 ≤ 1 :=
    htrace.trans ((mul_le_of_le_one_right (Schatten.trace_transpose_mul_self_nonneg X) h₂Y).trans h₂X)
  have hcycle : (CFC.sqrt A * X * CFC.sqrt B * Z).trace = (X * Y).trace := by
    calc
      _ = (CFC.sqrt A * (X * (CFC.sqrt B * Z))).trace := by simp only [Matrix.mul_assoc]
      _ = ((X * (CFC.sqrt B * Z)) * CFC.sqrt A).trace := trace_mul_comm _ _
      _ = _ := by simp only [Y, Matrix.mul_assoc]
  rw [hcycle]
  exact (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp (by simpa only [sq_abs, one_pow] using hsq)

theorem sandwich_le_one {A : Matrix I I ℝ} {B : Matrix J J ℝ} {X : Matrix I J ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (h₂A : (Aᵀ * A).trace ≤ 1) (h₂B : (Bᵀ * B).trace ≤ 1)
    (h₂X : (Xᵀ * X).trace ≤ 1) : mass (CFC.sqrt A * X * CFC.sqrt B) ≤ 1 := by
  obtain ⟨Z, hZ, he⟩ := mass_attain (CFC.sqrt A * X * CFC.sqrt B)
  rw [← he]
  exact (le_abs_self _).trans (sandwich_trace_le_one hA hB h₂A h₂B h₂X Z hZ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
