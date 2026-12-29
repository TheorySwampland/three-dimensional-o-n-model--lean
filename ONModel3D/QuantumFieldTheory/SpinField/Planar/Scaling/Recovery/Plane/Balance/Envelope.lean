module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Kronecker
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Reflection
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! The sum of polar moduli gives a tensor product upper bound for a positive reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix
open scoped MatrixOrder Kronecker

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

def envelope (X : J → Matrix I I ℝ) : Matrix I I ℝ :=
  ∑ j, (CFC.sqrt ((X j)ᵀ * X j) + CFC.sqrt (X j * (X j)ᵀ))

theorem envelope_nonneg (X : J → Matrix I I ℝ) : 0 ≤ envelope X :=
  Finset.sum_nonneg fun j _ =>
    add_nonneg (CFC.sqrt_nonneg ((X j)ᵀ * X j)) (CFC.sqrt_nonneg (X j * (X j)ᵀ))

theorem envelope_trace (X : J → Matrix I I ℝ) :
    (envelope X).trace = 2 * ∑ j, nuclear (X j) := by
  rw [envelope,trace_sum]
  calc
    _ = ∑ j, (nuclear (X j) + nuclear (X j)ᵀ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [trace_add,nuclear,nuclear,transpose_transpose]
    _ = _ := by simp only [nuclear_transpose,Finset.sum_add_distrib,two_mul]

theorem envelope_dominate (X : J → Matrix I I ℝ) (hX : 0 ≤ reflected X) :
    reflected X ≤ envelope X ⊗ₖ envelope X := by
  let Y (j : J) := CFC.sqrt ((X j)ᵀ * X j)
  let Z (j : J) := CFC.sqrt (X j * (X j)ᵀ)
  let D (j : J) := X j ⊗ₖ X j
  have hY (j : J) : 0 ≤ Y j := CFC.sqrt_nonneg _
  have hZ (j : J) : 0 ≤ Z j := CFC.sqrt_nonneg _
  have hsym : (reflected X)ᵀ = reflected X := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hX.posSemidef.isHermitian.eq
  have hpart (j : J) : Y j + Z j ≤ envelope X :=
    Finset.single_le_sum (f := fun k => Y k + Z k)
      (fun k _ => add_nonneg (hY k) (hZ k)) (Finset.mem_univ j)
  have hD (j : J) : D j + (D j)ᵀ ≤ Y j ⊗ₖ Y j + Z j ⊗ₖ Z j := by
    have hp : 0 ≤ (X j)ᵀ * X j := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (posSemidef_conjTranspose_mul_self (X j)).nonneg
    have hq : 0 ≤ X j * (X j)ᵀ := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact (posSemidef_self_mul_conjTranspose (X j)).nonneg
    have ht : (D j)ᵀ = (X j)ᵀ ⊗ₖ (X j)ᵀ := by
      simpa only [D,conjTranspose_eq_transpose_of_trivial] using
        conjTranspose_kronecker (X j) (X j)
    have h := absolute (D j)
    rw [ht,show D j = X j ⊗ₖ X j from rfl,← mul_kronecker_mul,← mul_kronecker_mul,
      sqrt_kron hp hp,sqrt_kron hq hq] at h
    exact h
  calc
    reflected X ≤ reflected X + reflected X := le_add_of_nonneg_right hX
    _ = ∑ j, (D j + (D j)ᵀ) := by
      rw [Finset.sum_add_distrib,← transpose_sum]
      change reflected X + reflected X = reflected X + (reflected X)ᵀ
      rw [hsym]
    _ ≤ ∑ j, ((Y j + Z j) ⊗ₖ envelope X) := by
      refine Finset.sum_le_sum fun j _ => (hD j).trans ?_
      rw [add_kronecker]
      exact add_le_add
        (kron_mono (hY j) le_rfl (hY j) ((le_add_of_nonneg_right (hZ j)).trans (hpart j)))
        (kron_mono (hZ j) le_rfl (hZ j) ((le_add_of_nonneg_left (hY j)).trans (hpart j)))
    _ = envelope X ⊗ₖ envelope X :=
      (LinearMap.map_sum₂ (kroneckerBilinear (R := ℝ) (α := ℝ)) Finset.univ
        (fun j => Y j + Z j) (envelope X)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
