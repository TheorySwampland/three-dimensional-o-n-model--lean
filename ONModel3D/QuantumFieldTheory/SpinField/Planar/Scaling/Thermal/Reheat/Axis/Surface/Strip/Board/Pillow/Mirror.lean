module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Column

/-! All three spatial mirrors use end matrices independent of their intervening lengths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Rect Line Label endpoint vertical horizontal Oriented)
open Strip.Board.Space
  (inside body cover idle join cylinder line_product oriented_body idle_comp
   cover_comp join_comp join_comm)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (alternate four FourIndex)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Quad twins twins_pow pairing pairing_sum pairing_twins pairing_kernel
   sew_entry Strip Loop Belt retain loopEnd)
open Strip.Board.Space
  (openEdge quad_join quad_cover loopEdge loop_attach circle circle_pow)
open Optimize
open scoped Kronecker

set_option synthInstance.maxSize 2048

variable (d a b c : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]

local notation "I" => Active d L n
local notation "T" => duration L g

def bandEnd (i : Bool → Bool → Strip n T a) : Matrix (F I) (F I) ℝ :=
  Matrix.of fun u v => bandRead β n T d a c (mask L g u v) i

theorem inner_sew :
    let e := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    let P := (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 1) (face I 1) =
      sew (innerEnd d L g n) (twins (twins (Strip.Board.Space.strip β n T d)) ^ b.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,inner_entry β d a b c L g]
  refine Eq.trans ?_ (sew_entry (innerEnd d L g n) (twins (twins (Strip.Board.Space.strip β n T d)) ^ b.val) u v).symm
  refine (quad_cover β n T d b
    (marks L g (face I 1 u) (face I 1 v))).symm.trans ?_
  rw [mask_band,mask_band]
  rfl

theorem band_sew :
    let e := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    let P := (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 1) (face I 1) =
      sew (bandEnd β d a c L g n) (twins (twins (Strip.Board.Space.strip β n T a)) ^ b.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,outer_entry β d a b c L g]
  refine Eq.trans ?_ (sew_entry (bandEnd β d a c L g n) (twins (twins (Strip.Board.Space.strip β n T a)) ^ b.val) u v).symm
  refine (band_pairing β n T d a b c
    (marks L g (face I 1 u) (face I 1 v))).symm.trans ?_
  rw [mask_band,mask_band]
  rfl

def gapEnd (i : Bool → Loop n T d a) : Matrix (F I) (F I) ℝ :=
  Matrix.of fun u v => gapRead β n T d a b (mask L g u v) i

def crossEnd (i : Bool → Loop n T b c) : Matrix (F I) (F I) ℝ :=
  Matrix.of fun u v => columnRead β n T d b c (mask L g u v) i

theorem gap_sew :
    let e := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    let P := (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 2) (face I 2) =
      sew (gapEnd β d a b L g n) (twins (circle β n T d a) ^ c.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,outer_entry β d a b c L g]
  refine Eq.trans ?_ (sew_entry (gapEnd β d a b L g n) (twins (circle β n T d a) ^ c.val) u v).symm
  refine (gap_pairing β n T d a b c
    (marks L g (face I 2 u) (face I 2 v))).symm.trans ?_
  exact congrArg₂ (pairing _) (congrArg (gapRead β n T d a b) (mask_gap L g u v false))
    (congrArg (gapRead β n T d a b) (mask_gap L g u v true))

theorem column_sew :
    let e := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    let P := (Time.active (Strip.Board.Double.layer β D n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 3) (face I 3) =
      sew (crossEnd β d b c L g n) (twins (circle β n T b c) ^ a.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,outer_entry β d a b c L g]
  refine Eq.trans ?_ (sew_entry (crossEnd β d b c L g n) (twins (circle β n T b c) ^ a.val) u v).symm
  refine (column_pairing β n T d a b c
    (marks L g (face I 3 u) (face I 3 v))).symm.trans ?_
  exact congrArg₂ (pairing _) (congrArg (columnRead β n T d b c) (mask_column L g u v false))
    (congrArg (columnRead β n T d b c) (mask_column L g u v true))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Tile
end
