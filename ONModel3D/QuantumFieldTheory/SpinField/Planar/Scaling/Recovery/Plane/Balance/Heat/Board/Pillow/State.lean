module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Four.Overlap

/-! Normalization and time prices on the very same angular boards
as in the physical four-hole overlap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Matrix Optimize Pressure
open Pressure.Thermal.Pillow (alternate four fourSize gluing)
open scoped Classical MatrixOrder Matrix.Norms.L2Operator

set_option synthInstance.maxSize 2048

abbrev Mask := Finset (Thermal.Pillow.Tile fourSize)

def Z (n : ℕ) (d a b c t : ℕ+) (k : Mask) : ℝ :=
  let G := gluing (alternate d a) (alternate b c) k
  Thermal.Matrix.Z n t (G.step 0) (G.step 1)

def rate (n : ℕ) (d a b c : ℕ+) (k : Mask) : ℝ :=
  let G := gluing (alternate d a) (alternate b c) k
  ‖Thermal.Matrix.transfer n (G.step 0) (G.step 1)‖

theorem Z_pos (n : ℕ) (d a b c t : ℕ+) (k : Mask) : 0 < Z n d a b c t k :=
  Thermal.Matrix.Z_pos n t _ _

structure TimePrice (n : ℕ) (d a b c L m : ℕ+) (k : Mask) (C r ε : ℝ) : Prop where
  active : Real.log (Z n d a b c (2*L) k) - (2*L:ℕ+).val * Real.log (rate n d a b c k) ≤
    2*(C*r)
  moment : Real.log (Z n d a b c m k) - m.val * Real.log (rate n d a b c k) ≤ ε*r/2

variable {X I : Type} [Fintype X] [DecidableEq X] (D : Double X) (n L g : ℕ)
    (e : F I ≃ (Fin L → D.Ports n 1))

def rotated (j : Fin 4) : Matrix (G I) (G I) ℝ :=
  let P := (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
  P.submatrix (face I j) (face I j)

theorem rotated_data [Fintype I] (j : Fin 4) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    0 ≤ rotated D n L g e j ∧
      (rotated D n L g e j).trace = Thermal.Matrix.Z n t (D.step 0) (D.step 1) := by
  have hp := Time.active_nonneg (D.layer n) L g
  refine ⟨((hp.posSemidef.submatrix (e.prodCongr e)).submatrix (face I j)).nonneg,?_⟩
  let E := (face I j).trans (e.prodCongr e)
  exact (E.sum_comp fun i => Time.active (D.layer n) L g i i).trans
    (D.trace_active n L g t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
