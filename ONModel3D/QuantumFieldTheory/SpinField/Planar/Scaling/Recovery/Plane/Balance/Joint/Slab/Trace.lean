module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Slab

/-! The bracket of the two weighted time slabs is the squared beam norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open Heat.Board
open scoped Kronecker

variable {U K I O : Type} [Fintype U] [Fintype K] [Fintype I] [Fintype O]

theorem density_trace (V : Matrix (U × K) (D I) ℝ) (W : O → Matrix I I ℝ)
    (J : Matrix U U ℝ) (hJ : Jᵀ = J) :
    let A := reshuffle (active (turn V) J)
    (Time.density V W * (J ⊗ₖ J)).trace =
      (A * reflected W * Aᵀ * (reflected W)ᵀ).trace := by
  have hs (i j : U) : J j i = J i j := congrFun (congrFun hJ i) j
  dsimp only
  rw [turn_channel]
  conv_lhs =>
    simp only [trace,diag_apply,Matrix.mul_apply,Fintype.sum_prod_type,kronecker_apply]
    simp only [Time.density_entry]
  simp only [transpose_sum,transpose_smul,Matrix.sum_mul,Matrix.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,trace_sum,trace_smul,smul_eq_mul]
  let F (i j k l : U) := J i k * J j l *
    (Time.channel V i k * reflected W * (Time.channel V j l)ᵀ * (reflected W)ᵀ).trace
  have hL : ∀ i j k l : U,
      (Time.channel V i k * reflected W * (Time.channel V j l)ᵀ * (reflected W)ᵀ).trace *
        (J k i * J l j) = F i j k l := by
    intro i j k l
    rw [hs i k,hs j l]
    exact mul_comm ((Time.channel V i k * reflected W * (Time.channel V j l)ᵀ *
      (reflected W)ᵀ).trace) (J i k * J j l)
  have hR (i j k l : U) : J j l * (J i k *
      (Time.channel V i k * reflected W * (Time.channel V j l)ᵀ * (reflected W)ᵀ).trace) = F i j k l := by
    dsimp only [F]
    rw [← mul_assoc,mul_comm (J j l) (J i k)]
  simp only [hL,Finset.mul_sum,hR]
  calc
    _ = ∑ i, ∑ k, ∑ j, ∑ l, F i j k l := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ p : U × U, ∑ q : U × U, F p.1 q.1 p.2 q.2 := by simp only [Fintype.sum_prod_type]
    _ = ∑ q : U × U, ∑ p : U × U, F p.1 q.1 p.2 q.2 := Finset.sum_comm
    _ = _ := by simp only [Fintype.sum_prod_type]

theorem density_trace_beam (V : Matrix (U × K) (D I) ℝ) (W : O → Matrix I I ℝ)
    (J : Matrix U U ℝ) (hJ : Jᵀ = J)
    {M : Matrix (D I) (D I) ℝ} (hM : Mᵀ = M) (hSq : M*M = reflected W) :
    (Time.density V W * (J ⊗ₖ J)).trace =
      ((beam (turn V) M J)ᵀ * beam (turn V) M J).trace := by
  rw [density_trace V W J hJ,← hSq,transpose_mul,hM]
  let A := reshuffle (active (turn V) J)
  change (A * (M*M) * Aᵀ * (M*M)).trace = ((M*A*M)ᵀ * (M*A*M)).trace
  calc
    _ = ((A * (M*M)) * (Aᵀ * (M*M))).trace := by rw [Matrix.mul_assoc]
    _ = ((Aᵀ * (M*M)) * (A * (M*M))).trace := trace_mul_comm _ _
    _ = ((Aᵀ * (M*M) * A * M) * M).trace := by simp only [Matrix.mul_assoc]
    _ = (M * (Aᵀ * (M*M) * A * M)).trace := trace_mul_comm _ _
    _ = _ := by simp only [transpose_mul,hM,Matrix.mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
