module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Cap.Half
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Layer
import Mathlib.Tactic.Ring

/-! The one-sided layer and its endpoint cap are expressed using their open angular legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Matrix NonGaussian
open Light.Slab
open Recovery.Plane.Balance
open Recovery.Plane.Balance.Heat.Board
open scoped Classical Kronecker

variable {X : Type} [Fintype X] (D : Double X) (n : ℕ)

def leg : Matrix (D.SpinTable n) (D.SpinTable n) ℝ := Matrix.of (Layer.legs n)

def vertical : Matrix (D.SpinTable n) (D.SpinTable n) ℝ := leg D n * (leg D n)ᵀ

def slice (z : D.Ports n 1 × D.Ports n 0) (u : D.SpinTable n) : ℝ :=
  D.weight n u * Layer.openLegs n (D.bind 1) (D.bind 0) u z

def cap (z : D.Ports n 1 × D.Ports n 0) (u : D.SpinTable n) : ℝ :=
  Real.sqrt (D.weight n u) * openLegsHalf n (D.bind 1) (D.bind 0) u z

def tip (z : D.Ports n 1 × D.Ports n 0) : Matrix (D.SpinTable n) (D.SpinTable n) ℝ :=
  Matrix.diagonal (cap D n z) * leg D n

theorem layer_eq (z : D.Ports n 1 × D.Ports n 0) :
    D.layer n z = (leg D n)ᵀ * Matrix.diagonal (slice D n z) * leg D n := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, leg, Matrix.of_apply, Double.layer, Layer.layer, slice]
  exact Finset.sum_congr rfl fun a _ => by ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
