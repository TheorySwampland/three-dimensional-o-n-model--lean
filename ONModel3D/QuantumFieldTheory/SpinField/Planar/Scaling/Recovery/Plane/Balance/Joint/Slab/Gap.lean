module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Slab.Trace
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Tail.Compression
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-! A residual time gap contributes only its transfer operator norm on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open Heat.Board
open Scaling.Equator.Contact.Outer.Tail (trace_mono_left trace_mono_right)
open scoped Kronecker MatrixOrder Matrix.Norms.L2Operator

variable {U K I O : Type} [Fintype U] [Fintype K] [Fintype I] [Fintype O] [DecidableEq I]

theorem density_gap (V : Matrix (U × K) (D I) ℝ) (W : O → Matrix I I ℝ)
    (J : Matrix U U ℝ) (hJ : Jᵀ = J) (T : Matrix (D I) (D I) ℝ) (hT : T.PosSemidef)
    (a r : ℕ) (hSq : reflected W = T^(4*a+r)) :
    (Time.density V W * (J ⊗ₖ J)).trace ≤
      (‖T‖ ^ r)^2 * ((beam (turn V) (T^(2*a)) J)ᵀ * beam (turn V) (T^(2*a)) J).trace := by
  let A := reshuffle (active (turn V) J)
  let M := T^(2*a)
  let B := beam (turn V) M J
  let C := T^r
  let c := ‖T‖ ^ r
  let H : Matrix (D I) (D I) ℝ := c • 1
  have hM : Mᵀ = M := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hT.pow (2*a)).isHermitian.eq
  have hG' : (T^(4*a+r))ᵀ = T^(4*a+r) := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hT.pow (4*a+r)).isHermitian.eq
  have hG : T^(4*a+r) = M*C*M := by
    dsimp only [M,C]
    rw [← pow_add,← pow_add]
    congr 1
    omega
  have hC : C.PosSemidef := hT.pow r
  have hn : ‖C‖ ≤ c := by
    dsimp only [C,c]
    cases r with
    | zero =>
      rw [pow_zero,pow_zero,← l2_opNorm_toEuclideanCLM,map_one]
      exact ContinuousLinearMap.norm_id_le
    | succ r => exact norm_pow_le' T (Nat.succ_pos r)
  have hcap : C ≤ H := by
    change C ≤ c • (1 : Matrix (D I) (D I) ℝ)
    rw [← Algebra.algebraMap_eq_smul_one]
    exact le_algebraMap_of_spectrum_le
      (fun x hx => (Real.le_norm_self x).trans ((spectrum.norm_le_norm_of_mem hx).trans hn))
      (isHermitian_iff_isSelfAdjoint.mp hC.isHermitian)
  have hH : H.PosSemidef := Matrix.PosSemidef.one.smul (pow_nonneg (norm_nonneg T) r)
  have hBC : (B*C*Bᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hC.mul_mul_conjTranspose_same B
  have hBH : B*C*Bᵀ ≤ B*H*Bᵀ := by
    rw [Matrix.le_iff,← Matrix.sub_mul,← Matrix.mul_sub,← conjTranspose_eq_transpose_of_trivial B]
    exact (Matrix.le_iff.mp hcap).mul_mul_conjTranspose_same B
  rw [density_trace V W J hJ,hSq,hG',hG]
  change (A * (M*C*M) * Aᵀ * (M*C*M)).trace ≤ c^2 * (Bᵀ*B).trace
  calc
    _ = ((A * (M*C*M) * Aᵀ * (M*C)) * M).trace := by simp only [Matrix.mul_assoc]
    _ = (M * (A * (M*C*M) * Aᵀ * (M*C))).trace := trace_mul_comm _ _
    _ = (B*C*Bᵀ*C).trace := by
      change _ = ((M*A*M) * C * (M*A*M)ᵀ * C).trace
      simp only [transpose_mul,hM,Matrix.mul_assoc]
    _ ≤ (B*C*Bᵀ*H).trace := trace_mono_right hBC hcap
    _ ≤ (B*H*Bᵀ*H).trace := trace_mono_left hH hBH
    _ = _ := by
      simp only [H,Matrix.mul_smul,Matrix.smul_mul,smul_smul,Matrix.mul_one,trace_smul,
        smul_eq_mul,pow_two,trace_mul_comm B Bᵀ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
