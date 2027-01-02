module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Exterior.Measured.Cost.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Gram
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Both ordinary matrix rows and the nearby Gram inverses are read at one base period. The approximation threshold is fixed before the layer and the measurement are chosen. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost

open Finset Filter Network Network.Flow WordJet
open Flow.Joint.Density (bridgeMatrix)
open Meet.Graph (Entries)
open Real (exp log)
open scoped Classical Matrix Topology

variable {κ : Type} [Fintype κ] {F : Frame κ} {k n T : ℕ} {A B Z R δ ε : ℝ}

variable [DecidableEq κ] {f : Flow.Family → Direction} {W r : ℝ}

structure Permit (F : Frame κ) (f : Flow.Family → Direction)
    (T k : ℕ) (W R r : ℝ) : Prop where
  ordinary : Entries (testNorm k 1) (Arm.inverse (bridgeMatrix F f 0)) (exp W)
  close : ∀ M : Matrix κ κ Direction, Entries (testNorm k 1) (M-bridgeMatrix F f 0)
      (exp (-(2*R)*W)) →
    Entries (testNorm k 1) (Arm.inverse M) (exp r) ∧
    Entries (testNorm k 1) (Arm.inverse M - Arm.inverse (bridgeMatrix F f 0))
      (exp (-R*W))
  ladder : ∀ j < T, Entries (testNorm k 1) (bridgeMatrix F f (j+1)) (exp (W-log 2*j))
  vacancy : ∀ j < T, ∀ i v, testNorm k 1 (vacuum F f j i v) ≤ exp (W-log 2*j)

variable (h : Permit F f T k W R r) (hd : δ ≤ log 2)

include h hd

theorem Permit.upper (j : ℕ) (hj : j < T) :
    Entries (testNorm k 1) (bridgeMatrix F f (j+1)) (exp (W-δ*j)) := by
  intro i v
  exact (h.ladder j hj i v).trans (Real.exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) _))

theorem Permit.lower (j : ℕ) (hj : j < T) (i : κ) (v : Fin 1) :
    testNorm k 1 (vacuum F f j i v) ≤ exp (W-δ*j) :=
  (h.vacancy j hj i v).trans (Real.exp_le_exp.mpr
    (sub_le_sub_left (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _)) _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Exterior.Measured.Cost
end
