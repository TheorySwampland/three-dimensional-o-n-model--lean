module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.First
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Column

/-! The remaining two spatial mirrors in the complementary board.
The gap end is independent of the height of the two gaps, the
crosswise end is independent of the horizontal separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Space Optimize
open Pressure.Thermal.Pillow (alternate four)
open scoped Classical

set_option synthInstance.maxSize 2048

variable (d a b c : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]

local notation "I" => Active d L n
local notation "T" => duration L g

def gapEnd (i : Bool → Loop n T d a) : Matrix (F I) (F I) ℝ :=
  Matrix.of fun u v => gapRead n T d a b (mask L g u v) i

def crossEnd (i : Bool → Loop n T b c) : Matrix (F I) (F I) ℝ :=
  Matrix.of fun u v => columnRead n T d b c (mask L g u v) i

theorem gap_sew :
    let e := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    let P := (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 2) (face I 2) =
      Board.sew (gapEnd d a b L g n) (twins (circle n T d a) ^ c.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,outer_entry d a b c L g]
  refine Eq.trans ?_ (sew_entry (gapEnd d a b L g n) (twins (circle n T d a) ^ c.val) u v).symm
  refine (gap_pairing n T d a b c
    (marks L g (face I 2 u) (face I 2 v))).symm.trans ?_
  exact congrArg₂ (pairing _) (congrArg (gapRead n T d a b) (mask_gap L g u v false))
    (congrArg (gapRead n T d a b) (mask_gap L g u v true))

theorem column_sew :
    let e := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    let P := (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 3) (face I 3) =
      Board.sew (crossEnd d b c L g n) (twins (circle n T b c) ^ a.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,outer_entry d a b c L g]
  refine Eq.trans ?_ (sew_entry (crossEnd d b c L g n) (twins (circle n T b c) ^ a.val) u v).symm
  refine (column_pairing n T d a b c
    (marks L g (face I 3 u) (face I 3 v))).symm.trans ?_
  exact congrArg₂ (pairing _) (congrArg (columnRead n T d b c) (mask_column L g u v false))
    (congrArg (columnRead n T d b c) (mask_column L g u v true))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
