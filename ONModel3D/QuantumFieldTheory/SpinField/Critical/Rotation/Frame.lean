module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Mirrors
public import NonzeroQFT.SpectralPacketSupport
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.Time

/-! The same oblique displacement has two decompositions into
a positive normal displacement and an arbitrary tangent displacement.
The factor one half matches the variables u and v of (6). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

open MeasureTheory Filter QFTInfra.Foundation
open Reconstruction
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (FieldMirror PacketNormal coordinateFieldMirror diagonalFieldMirror negativeDiagonalFieldMirror
    coordinate_packetNormal diagonal_packetNormal negativeDiagonal_packetNormal
    diagonal_isForwardNormal negativeDiagonal_isForwardNormal)

variable {m : FieldMirror} {n τ : Point 2}

theorem half_admissible (hn : PacketNormal m n) (x : Point 2) (hx : 0 ≤ m.level x) :
    Admissible (half m) x := by
  intro k z hz i
  change 0 < m.level (z i + x)
  rw [hn.level_add]
  exact add_pos_of_pos_of_nonneg (hz i) hx

def normal (hn : PacketNormal m n) : Reconstruction.Normal m.reflect (half m) :=
  ⟨n,hn.reflected,fun t ht => half_admissible hn _ (by
    rw [hn.level_smul]
    exact mul_nonneg ht hn.positive.le)⟩

def displacement (hn : PacketNormal m n) (x : Point 2) (hx : 0 ≤ m.level x) :
    offsets m.reflect (half m) :=
  ⟨x,half_admissible hn x hx,half_admissible hn _ (by
    simpa only [hn.level_neg,hn.level_reflect,neg_neg] using hx)⟩

def tangent (hn : PacketNormal m n) (hτ : m.level τ = 0) (t : ℝ) :
    offsets m.reflect (half m) :=
  displacement hn (t • τ) (by rw [hn.level_smul,hτ,mul_zero])

theorem continuous_tangent (hn : PacketNormal m n) (hτ : m.level τ = 0) :
    Continuous (tangent hn hτ) :=
  (continuous_id.smul continuous_const).subtype_mk _

def axis (i : Fin 3) : Point 2 := Pi.single i 1

def plus (i j : Fin 3) : Point 2 := (1/2 : ℝ) • (axis i + axis j)

def minus (i j : Fin 3) : Point 2 := (1/2 : ℝ) • (axis i - axis j)

def shift (i j : Fin 3) (a u v : ℝ) : Point 2 :=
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

theorem shift_plus (i j : Fin 3) (a u v : ℝ) :
    shift i j (2*a) u v =
      a • axis i + a • axis i + (u • plus i j + v • minus i j) := by
  unfold shift plus minus
  module

theorem shift_minus (i j : Fin 3) (a u v : ℝ) :
    shift i j (2*a) u v =
      a • axis i + a • axis i + (v • minus i j + u • plus i j) := by
  rw [shift_plus,add_comm (u • plus i j)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation
end
