module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Rotation.Pair
public import NonzeroQFT.SpectralPacketFrame

/-! Displacement coordinates for one real smear. These formulas specialize
Critical.Rotation.Frame and PacketCone without a joint moment family or
its reconstruction assumptions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Rotation

open Critical (RealTest)

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
    coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal
    diagonal_isForwardNormal negativeDiagonal_isForwardNormal
    coordinatePacketTransverse coordinatePacketTransverse_apply)

def axis (i : Fin 3) : Point 2 := Pi.single i 1

def plus (i j : Fin 3) : Point 2 := (1/2 : ℝ) • (axis i + axis j)

def minus (i j : Fin 3) : Point 2 := (1/2 : ℝ) • (axis i - axis j)

def frameShift (i j : Fin 3) (a u v : ℝ) : Point 2 :=
  (a + (u+v)/2) • axis i + ((u-v)/2) • axis j

variable {i j : Fin 3}

theorem axis_forward (i : Fin 3) : PacketNormal (coordinateFieldMirror i) (axis i) :=
  coordinate_packetNormal i

theorem plus_forward (hij : i ≠ j) :
    PacketNormal (negativeDiagonalFieldMirror i j hij) (plus i j) := by
  have h := negativeDiagonal_packetNormal i j hij
  refine ⟨?_,h.level_add,h.level_smul,h.level_reflect,?_⟩
  · rw [plus,axis,axis,map_smul,(negativeDiagonal_isForwardNormal i j hij).reflected,smul_neg]
  · norm_num [plus,axis,negativeDiagonalFieldMirror,hij,hij.symm]

theorem minus_forward (hij : i ≠ j) :
    PacketNormal (diagonalFieldMirror i j hij) (minus i j) := by
  have h := diagonal_packetNormal i j hij
  refine ⟨?_,h.level_add,h.level_smul,h.level_reflect,?_⟩
  · rw [minus,axis,axis,map_smul,(diagonal_isForwardNormal i j hij).reflected,smul_neg]
  · norm_num [minus,axis,diagonalFieldMirror,hij,hij.symm]

theorem plus_tangent (hij : i ≠ j) :
    (diagonalFieldMirror i j hij).level (plus i j) = 0 := by
  simp [diagonalFieldMirror,plus,axis,hij,hij.symm]

theorem minus_tangent (hij : i ≠ j) :
    (negativeDiagonalFieldMirror i j hij).level (minus i j) = 0 := by
  simp [negativeDiagonalFieldMirror,minus,axis,hij,hij.symm]

theorem coordinate_single (i : Fin 3) (j : Fin 2) (x : ℝ) :
    coordinatePacketTransverse i (EuclideanSpace.single j x) = x • axis (i.succAbove j) := by
  rw [coordinatePacketTransverse_apply]
  fin_cases j <;> simp [axis]

end Rotation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
