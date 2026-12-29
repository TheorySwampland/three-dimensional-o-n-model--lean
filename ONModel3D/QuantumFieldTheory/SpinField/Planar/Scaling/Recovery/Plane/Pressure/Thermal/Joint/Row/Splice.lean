module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Full
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Row.Rejoin

/-! Closing unmarked seams gives a single crossing of the two pairs of columns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row

open _root_.Matrix
open Scaling.Equator.Loop.Time.Light.Slab
open Balance.Heat.Board.Pillow.Tile (even odd)
open Pressure.Thermal.Pillow (alternate)
open scoped Classical Kronecker

open Balance.Joint.Column (pairLayer crossLayer)
open Balance.Joint.Column.Layer (layer)

variable {K O : Type} [Fintype K] [Fintype O]
    (n : ℕ) (d a y : ℕ+) (τ : K ⊕ O ≃ Rim y)

def leftFaces : ((O → Angular.Bits n) × (K → Angular.Bits n)) ≃ Faces n y :=
  (splitFaces n τ).trans (rim n y).symm

def rightFaces : ((O → Angular.Bits n) × (K → Angular.Bits n)) ≃ Faces n y :=
  (splitFaces n τ).trans (eastRim n y)

theorem splice (p : (K → Angular.Bits n) × (K → Angular.Bits n)) :
    opened n (fun j x => x + ![(1,0),(0,1)] j)
      (left d a y ∘ pin d y ∘ τ ∘ Sum.inl)
      (right d a y ∘ pin a y ∘ mate y ∘ τ ∘ Sum.inl) p =
      (crossLayer (pairLayer (layer n d y) (leftFaces n y τ))
        (pairLayer (layer n a y) (rightFaces n y τ)) p).submatrix
          (pack n d a y) (pack n d a y) := by
  refine (rejoin n τ (fun j x => x + ![(1,0),(0,1)] j)
    (left d a y ∘ pin d y) (right d a y ∘ pin a y ∘ mate y) p.1 p.2).trans ?_
  ext i j
  simp only [crossLayer,submatrix_apply,Matrix.sum_apply]
  refine Finset.sum_congr rfl fun o _ => ?_
  exact congrArg (fun M => M i j) (full n d a y (splitFaces n τ) (o,p.1) (o,p.2))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint.Row
end
