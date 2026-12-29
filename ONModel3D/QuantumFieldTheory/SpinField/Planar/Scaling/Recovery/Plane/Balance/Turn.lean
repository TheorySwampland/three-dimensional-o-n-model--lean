module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Fold.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Modes

/-! Each ordering places one reflecting plane first and retains both copies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance

open Matrix

open Optimize (D E F G)
open scoped MatrixOrder Kronecker

/-- Interchange the two outer binary indices. -/
def exchange (I : Type) : E I ≃ E I := (paired I I).symm

def bring {I : Type} (e : D I ≃ D I) : E I ≃ E I :=
  (exchange I).trans (e.prodCongr e)

/-- Read the same density along each of the four reflection axes. -/
def face (I : Type) : Fin 4 → (G I ≃ G I)
  | 0 => Equiv.refl _
  | 1 => exchange (E I)
  | 2 => bring (exchange (D I))
  | 3 => bring (bring (exchange I))

namespace Heat

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The four expansions can use different eigenbases and different numbers of terms. -/
def Faces (P : Matrix (G I) (G I) ℝ) (C r s ε : ℝ) : Prop :=
  ∀ j : Fin 4, Modes (P.submatrix (face I j) (face I j)) C r s ε

end Heat

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance
end
