module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Time.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Layer

/-! A half-time panel for the weighted exterior. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Duality

open Matrix
open Recovery.Plane.Balance
open Recovery.Plane.Balance.Heat.Board.Time (channel slab)
open scoped Kronecker Matrix.Norms.L2Operator

variable {I J K P : Type} [Fintype I] [Fintype J] [DecidableEq J] [Fintype K] [Fintype P]

/-- The doubled transfer through one half of the opening. The two endpoint
factors are the physical-to-virtual maps on the reflected spin tables. -/
def panel (A : I × K → Matrix J J ℝ) (link : Matrix (J × J) (J × J) ℝ)
    (b k : ℕ) (e : P ≃ (Fin b → I)) (w : Matrix P P ℝ) : Matrix (J × J) (J × J) ℝ :=
  link * (reflected A)^k *
    (∑ i, ∑ j, w i j • channel (slab A b) (e i) (e j)) *
      (reflected A)^k * linkᵀ

end Duality

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
