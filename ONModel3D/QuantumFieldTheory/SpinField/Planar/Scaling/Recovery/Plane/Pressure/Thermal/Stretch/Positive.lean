module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Mode
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Angular.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Direction

/-! At a reflection plane the weighted trace is a sum of squares.
Each additional layer multiplies that sum by at most its operator norm. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch

open Balance Balance.Heat
open UniqueCFT.Entropy.SSA (Resolution)
open _root_.Matrix
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {T : Matrix J J ℝ} {ρ : ℝ}

private theorem sew_trace (A : J → Matrix I I ℝ) (d : Resolution T) (H : Matrix I I ℝ) (m : ℕ) :
    (Board.sew A (T^m) * (H ⊗ₖ H)).trace =
      ∑ k, d.val k^m * ((Board.mode A d k * H).trace)^2 := by
  simp only [Board.sew_power A d m, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul,
    smul_eq_mul, ← mul_kronecker_mul, trace_kronecker, pow_two]

theorem sew_bound (A : J → Matrix I I ℝ) (hT : T.PosSemidef) (hρ : ‖T‖ ≤ ρ)
    (H : Matrix I I ℝ) {b u : ℕ} (h : b ≤ u) :
    0 ≤ (Board.sew A (T^b) * (H ⊗ₖ H)).trace ∧
    (Board.sew A (T^u) * (H ⊗ₖ H)).trace ≤
      ρ^(u-b) * (Board.sew A (T^b) * (H ⊗ₖ H)).trace := by
  obtain ⟨d, hd⟩ := Board.real_spectrum hT
  simp only [sew_trace A d H]
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (pow_nonneg (d.nonneg k) _) (sq_nonneg _),?_⟩
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  calc
    d.val k^u = d.val k^(u-b) * d.val k^b := by rw [← pow_add, Nat.sub_add_cancel h]
    _ ≤ ρ^(u-b) * d.val k^b :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d.nonneg k) ((hd k).trans hρ) _)
        (pow_nonneg (d.nonneg k) _)

set_option synthInstance.maxSize 1024 in
theorem face_bound (j : Fin 4) (A : J → Matrix (Optimize.F I) (Optimize.F I) ℝ)
    (hT : T.PosSemidef) (hρ : ‖T‖ ≤ ρ) (H : Matrix I I ℝ) {b u : ℕ} (h : b ≤ u)
    {P Q : Matrix (Optimize.G I) (Optimize.G I) ℝ}
    (hP : P.submatrix (face I j) (face I j) = Board.sew A (T^b))
    (hQ : Q.submatrix (face I j) (face I j) = Board.sew A (T^u)) :
    0 ≤ Optimize.price P H ∧ Optimize.price Q H ≤ ρ^(u-b) * Optimize.price P H := by
  let W := Optimize.twice (Optimize.twice (Optimize.twice H))
  have hp (U : Matrix (Optimize.G I) (Optimize.G I) ℝ) :
      Optimize.price U H = (U.submatrix (face I j) (face I j) * (W ⊗ₖ W)).trace := by
    calc
      _ = (permute (face I j) (U * Optimize.copies H)).trace :=
        (trace_permute (face I j) (U * Optimize.copies H)).symm
      _ = _ := by rw [permute_mul, face_fixed]; rfl
  rw [hp P, hp Q, hP, hQ]
  exact sew_bound A hT hρ W h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch
end
