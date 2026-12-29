module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Duality.Panel

/-! A half-panel with two cap labels and the common idle labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open Recovery.Plane.Balance.Heat.Board
open scoped Matrix

/-- The labels summed in a pairing of two active half-panels. -/
abbrev Idle (I K R : Type) (b k : ℕ) :=
  R × (Fin k → I × K) × (Fin b → K) × (Fin k → I × K) × R

variable {I J K P R : Type} [Fintype J] [DecidableEq J]

/-- The ordered real matrix along an active half-panel. -/
def half (A : I × K → Matrix J J ℝ) (cap : R → Matrix J J ℝ)
    (b k : ℕ) (e : P ≃ (Fin b → I)) (z : P × Idle I K R b k) : Matrix J J ℝ :=
  cap z.2.1 * Time.interval A k z.2.2.1 *
    Time.panel (Time.slab A b) (e z.1) z.2.2.2.1 *
    Time.interval A k z.2.2.2.2.1 * (cap z.2.2.2.2.2)ᵀ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
