module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Ends.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Slab.Gap
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Tangent

/-! One positive reciprocal weight controls the two actual time slabs, including residual gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open Heat.Board
open QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Linear (trace_mul_nonneg)
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {U K I O : Type} [Fintype U] [Fintype K] [Fintype I] [Fintype O] [DecidableEq I]

private theorem sqrt_density_gap (V : Matrix (U × K) (D I) ℝ) (Z : O → Matrix I I ℝ)
    (H : Matrix U U ℝ) (hh : Hᵀ = H) (T : Matrix (D I) (D I) ℝ) (hT : T.PosSemidef)
    (a r : ℕ) (hZ : reflected Z = T^(4*a+r)) :
    Real.sqrt ((Time.density V Z * (H ⊗ₖ H)).trace) ≤ ‖T‖^r * panelNorm (turn V) (T^(2*a)) H := by
  have h := Real.sqrt_le_sqrt (density_gap V Z H hh T hT a r hZ)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (pow_nonneg (norm_nonneg T) r)] at h
  exact h

variable {J O' : Type} [Fintype J] [Fintype O'] [DecidableEq J] [DecidableEq U] [DecidableEq K]

theorem reciprocal (V : Matrix (U × K) (D I) ℝ) (W : Matrix (U × K) (D J) ℝ)
    (Z : O → Matrix I I ℝ) (Y : O' → Matrix J J ℝ)
    (T : Matrix (D I) (D I) ℝ) (S : Matrix (D J) (D J) ℝ)
    (hT : T.PosSemidef) (ht : 0 ≤ reshuffle T) (hS : S.PosSemidef) (hs : 0 ≤ reshuffle S)
    (a r : ℕ) (hZ : reflected Z = T^(4*a+r)) (hY : reflected Y = S^(4*a+r))
    {b c : ℝ} (hb : Ends.Bound (turn V) (turn W) b)
    (hc : 4 * (T^a).trace^2 * (S^a).trace^2 * b < c) :
    ∃ H : Matrix U U ℝ, H.PosDef ∧
      Real.sqrt ((Time.density V Z * (H ⊗ₖ H)).trace *
        (Time.density W Y * (H ⊗ₖ H)⁻¹).trace) ≤ ‖T‖^r * ‖S‖^r * c^2 := by
  obtain ⟨H,hh,hweight⟩ := hb.test a hT ht hS hs hc
  refine ⟨H,hh,?_⟩
  have hHt : Hᵀ = H :=
    (conjTranspose_eq_transpose_of_trivial H).symm.trans hh.isHermitian.eq
  have hHinv : (H⁻¹)ᵀ = H⁻¹ :=
    (conjTranspose_eq_transpose_of_trivial H⁻¹).symm.trans hh.inv.isHermitian.eq
  have hfirst : 0 ≤ (Time.density V Z * (H ⊗ₖ H)).trace :=
    trace_mul_nonneg (Time.density_nonneg V Z).posSemidef (hh.posSemidef.kronecker hh.posSemidef)
  have hnT : 0 ≤ ‖T‖^r := pow_nonneg (norm_nonneg T) r
  have hnS : 0 ≤ ‖S‖^r := pow_nonneg (norm_nonneg S) r
  rw [inv_kronecker,Real.sqrt_mul hfirst]
  calc
    _ ≤ (‖T‖^r * panelNorm (turn V) (T^(2*a)) H) *
        (‖S‖^r * panelNorm (turn W) (S^(2*a)) H⁻¹) :=
      mul_le_mul (sqrt_density_gap V Z H hHt T hT a r hZ)
        (sqrt_density_gap W Y H⁻¹ hHinv S hS a r hY)
        (Real.sqrt_nonneg _) (mul_nonneg hnT (Real.sqrt_nonneg _))
    _ = (‖T‖^r * ‖S‖^r) *
        (panelNorm (turn V) (T^(2*a)) H * panelNorm (turn W) (S^(2*a)) H⁻¹) :=
      mul_mul_mul_comm _ _ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hweight.le (mul_nonneg hnT hnS)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
