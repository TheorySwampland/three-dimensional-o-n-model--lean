module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Joint.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Amplitude

/-! The active face of the actual time slab is the weighted sum of its pair channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint

open Matrix
open Optimize (D)
open Heat.Board
open UniqueCFT.Entropy (traceRight_apply)
open scoped Kronecker

variable {U K I : Type}

def turn (V : Matrix (U × K) (D I) ℝ) : Matrix U (D I × K) ℝ :=
  Matrix.of fun u t => V (u,t.2) t.1

theorem turn_channel [Fintype U] [Fintype K]
    (V : Matrix (U × K) (D I) ℝ) (J : Matrix U U ℝ) :
    reshuffle (active (turn V) J) = ∑ i, ∑ j, J i j • Time.channel V i j := by
  ext ⟨a,c⟩ ⟨b,d⟩
  simp only [reshuffle_apply,active,traceRight_apply,Matrix.mul_apply,transpose_apply,turn,
    Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Time.channel,Time.panel,
    kronecker_apply,Finset.sum_mul,Finset.mul_sum]
  let F (i j : U) (k : K) := V (i,k) (a,b) * J i j * V (j,k) (c,d)
  change (∑ k, ∑ j, ∑ i, F i j k) = _
  calc
    _ = ∑ j, ∑ k, ∑ i, F i j k := Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ k, F i j k := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ k, F i j k := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      dsimp only [F]
      rw [mul_comm (V (i,k) (a,b)) (J i j),mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Joint
end
