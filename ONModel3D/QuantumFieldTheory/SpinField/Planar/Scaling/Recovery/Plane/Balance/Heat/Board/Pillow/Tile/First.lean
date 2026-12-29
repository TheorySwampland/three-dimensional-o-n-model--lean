module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Band
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Separate

/-! The first spatial mirror on the actual active density. The same
end matrices apply to all positive heights, with only the intervening
transfer power changing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Space Optimize
open Pressure.Thermal.Pillow (alternate four)
open scoped Classical

set_option synthInstance.maxSize 1024

abbrev duration (L g : ℕ) [NeZero (2*L+2*g)] : ℕ+ :=
  ⟨2*L+2*g, NeZero.pos _⟩

variable {d : ℕ+} {n : ℕ}

def mask (L g : ℕ) (u v : F (Active d L n)) (s t : Bool) : Label n (2*L+2*g) d :=
  fun i => Time.loop L g
    (fun j => (pick u false s t j i,pick v false s t j i))
    (fun j => (pick u true s t j i,pick v true s t j i))

theorem mask_band (L g : ℕ) (u v : G (Active d L n)) (s : Bool) :
    marks L g (face (Active d L n) 1 u) (face (Active d L n) 1 v) s =
      mask L g (if s then u.2 else u.1) (if s then v.2 else v.1) := by
  funext r t i
  have hl (w : G (Active d L n)) :
      pick (face (Active d L n) 1 w).1 s r t = pick (if s then w.2 else w.1) false r t :=
    pick_face w 1 false s r t
  have hr (w : G (Active d L n)) :
      pick (face (Active d L n) 1 w).2 s r t = pick (if s then w.2 else w.1) true r t :=
    pick_face w 1 true s r t
  unfold marks mask
  rw [hl,hl,hr,hr]

theorem mask_gap (L g : ℕ) (u v : G (Active d L n)) (r : Bool) :
    (fun s t => marks L g (face (Active d L n) 2 u) (face (Active d L n) 2 v) s r t) =
      mask L g (if r then u.2 else u.1) (if r then v.2 else v.1) :=
  funext fun s => funext fun t => row_marks L g u v s r t

theorem mask_column (L g : ℕ) (u v : G (Active d L n)) (t : Bool) :
    (fun s r => marks L g (face (Active d L n) 3 u) (face (Active d L n) 3 v) s r t) =
      mask L g (if t then u.2 else u.1) (if t then v.2 else v.1) :=
  funext fun s => funext fun r => column_marks L g u v s r t

variable (d) (a b c : ℕ+) (L g n : ℕ) [NeZero (2*L+2*g)]

local notation "I" => Active d L n
local notation "T" => duration L g

def innerEnd (i : Bool → Bool → Strip n T d) : Matrix (F I) (F I) ℝ :=
  Matrix.of fun u v => Space.pack (fun r t => retain (mask L g u v r t)) i

def bandEnd (i : Bool → Bool → Strip n T a) : Matrix (F I) (F I) ℝ :=
  Matrix.of fun u v => bandRead n T d a c (mask L g u v) i

theorem inner_sew :
    let e := innerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) four
    let P := (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 1) (face I 1) =
      Board.sew (innerEnd d L g n) (twins (twins (strip n T d)) ^ b.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,inner_entry d a b c L g]
  refine Eq.trans ?_ (sew_entry (innerEnd d L g n) (twins (twins (strip n T d)) ^ b.val) u v).symm
  refine (quad_cover n T d b
    (marks L g (face I 1 u) (face I 1 v))).symm.trans ?_
  rw [mask_band,mask_band]
  rfl

theorem band_sew :
    let e := outerLabels d a b c L n
    let D := surface (alternate d a) (alternate b c) fourᶜ
    let P := (Time.active (D.layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)
    P.submatrix (face I 1) (face I 1) =
      Board.sew (bandEnd d a c L g n) (twins (twins (strip n T a)) ^ b.val) := by
  dsimp only
  refine Matrix.ext fun u v => ?_
  rw [Matrix.submatrix_apply,outer_entry d a b c L g]
  refine Eq.trans ?_ (sew_entry (bandEnd d a c L g n) (twins (twins (strip n T a)) ^ b.val) u v).symm
  refine (band_pairing n T d a b c
    (marks L g (face I 1 u) (face I 1 v))).symm.trans ?_
  rw [mask_band,mask_band]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
