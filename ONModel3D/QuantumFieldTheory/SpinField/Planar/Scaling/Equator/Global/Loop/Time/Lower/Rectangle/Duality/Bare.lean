module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Bare.Trail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Duality.Index
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Cap.Definition

/-! The unloaded cut walk is the complex image of the real active half-panel. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality

open Matrix
open Recovery.Plane.Balance.Heat.Board
open scoped Classical

/-- A bare walk through the actual layers has the prescribed real half-panel amplitude. -/
theorem bare_eq {X P : Type} [Fintype X] (D : Double X) (n b k : ℕ)
    (e : P ≃ (Fin b → D.Ports n 1))
    (z : P × Idle (D.Ports n 1) (D.Ports n 0) (D.Ports n 1 × D.Ports n 0) b k) :
    walk (fun r => (diagonal (Side.cap D n r)).map Complex.ofReal)
      (fun r => (diagonal (Side.slice D n r)).map Complex.ofReal)
      (fun _ => (Side.vertical D n).map Complex.ofReal)
      (flatten (D.Ports n 1) (D.Ports n 0) (D.Ports n 1 × D.Ports n 0) b k e z) =
    (half (D.layer n) (Side.tip D n) b k e z).map Complex.ofReal := by
  have hl : (fun r => (Side.leg D n)ᵀ * diagonal (Side.slice D n r) * Side.leg D n) = D.layer n :=
    funext fun r => (Side.layer_eq D n r).symm
  rw [flatten_half]
  simpa only [Side.vertical,Side.tip,hl] using
    walk_constant (Side.leg D n) (Side.cap D n) (fun r => diagonal (Side.slice D n r))
      (flatten (D.Ports n 1) (D.Ports n 0) (D.Ports n 1 × D.Ports n 0) b k e z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality
end
