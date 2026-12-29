module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Contact.Duality.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Cycle

/-! Cyclic angular propagation with an insertion on each doubled time edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side

open Recovery.Plane.Balance.Heat.Board
open scoped Classical

variable {X : Type} [Fintype X] (d : Double X) (n : ℕ)

def base (u v : d.Tables n) : ℝ :=
  vertical d n u.1 v.1 * vertical d n u.2 v.2

def cycle {m : ℕ} (p : Fin m → d.Signs n 1) (V : Fin m → d.Tables n → d.Tables n → ℂ) : ℂ :=
  (List.ofFn (fun t : Fin m => Matrix.of (fun u v : d.Tables n =>
    ((coreWeight d n (p t) u * base d n u v : ℝ) : ℂ) * V t u v))).prod.trace

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Duality.Side
end
