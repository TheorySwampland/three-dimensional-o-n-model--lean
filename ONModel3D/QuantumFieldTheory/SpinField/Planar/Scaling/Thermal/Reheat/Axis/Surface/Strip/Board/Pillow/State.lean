module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Mirror
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Joint.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.State

/-! Normalization and positivity for all four thermal orientations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four gluing)
open Filter StatisticalMechanics Matrix Optimize
open scoped MatrixOrder Matrix.Norms.L2Operator Classical

set_option synthInstance.maxSize 2048

variable (β : Length.Band)

def Z (n : ℕ) (d a b c t : ℕ+) (k : Mask) : ℝ :=
  let G := gluing (alternate d a) (alternate b c) k
  Periodic.Z β n t (G.step 0) (G.step 1)

def rate (n : ℕ) (d a b c : ℕ+) (k : Mask) : ℝ :=
  let G := gluing (alternate d a) (alternate b c) k
  ‖Periodic.transfer β n (G.step 0) (G.step 1)‖

theorem Z_pos (n : ℕ) (d a b c t : ℕ+) (k : Mask) : 0 < Z β n d a b c t k :=
  Periodic.Z_pos β n t _ _

structure TimePrice (n : ℕ) (d a b c L m : ℕ+) (k : Mask) (C r ε : ℝ) : Prop where
  active : Real.log (Z β n d a b c (2*L) k) - (2*L:ℕ+).val * Real.log (rate β n d a b c k) ≤
    2*(C*r)
  moment : Real.log (Z β n d a b c m k) - m.val * Real.log (rate β n d a b c k) ≤ ε*r/2

variable {X I : Type} [Fintype X] [DecidableEq X] (D : Double X) (n L g : ℕ)
    (e : F I ≃ (Fin L → D.Ports n 1))

def rotated (j : Fin 4) : Matrix (G I) (G I) ℝ :=
  let P := (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
  P.submatrix (face I j) (face I j)

theorem rotated_data [Fintype I] (j : Fin 4) (t : ℕ+) (ht : t.val = 2*L+2*g) :
    0 ≤ rotated β D n L g e j ∧
      (rotated β D n L g e j).trace = Periodic.Z β n t (D.step 0) (D.step 1) := by
  have hp := Time.active_nonneg (Strip.Board.Double.layer β D n) L g
  refine ⟨((hp.posSemidef.submatrix (e.prodCongr e)).submatrix (face I j)).nonneg,?_⟩
  let E := (face I j).trans (e.prodCongr e)
  exact (E.sum_comp fun i => Time.active (Strip.Board.Double.layer β D n) L g i i).trans
    (Strip.Board.Double.trace_active β D n L g t ht)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow
end
