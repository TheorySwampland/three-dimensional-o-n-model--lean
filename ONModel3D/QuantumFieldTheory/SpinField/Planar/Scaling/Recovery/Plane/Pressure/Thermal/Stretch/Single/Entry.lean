module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.First
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Mark

/-! The two active labels of a single aperture read the two horizontal
faces of its sole rectangle, in physical order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch.Single

open Balance.Heat.Board Balance.Heat.Board.Pillow
open Balance.Optimize (D E)
open Defect.Cell (tiles board ports faces)
open Space
open scoped Classical

set_option synthInstance.maxSize 1024

def onlyTile : ↥(tiles false) := ⟨(0,0),by decide⟩

local instance onlyOne : Unique ↥(tiles false) where
  default := onlyTile
  uniq := by decide

variable (d a b c : ℕ+) (L g n : ℕ)

local notation "W" => Defect.Cell.split d a
local notation "H" => Defect.Cell.split b c
local notation "A" => tiles false
local notation "S" => board d a b c false
local notation "I" => Active d L n

def matrix :=
  let e := faces d a b c false L n
  (Time.active ((S).layer n) L g).submatrix (e.prodCongr e) (e.prodCongr e)

def marks (u v : E I) (s : Bool) : Label n (2*L+2*g) d :=
  fun i => Time.loop L g
    (fun j => ((if s then u.1.2 else u.1.1) j i,(if s then v.1.2 else v.1.1) j i))
    (fun j => ((if s then u.2.2 else u.2.1) j i,(if s then v.2.2 else v.2.1) j i))

private def address (s : Bool) (i : Fin d.val) : Block W H A :=
  ⟨onlyTile,i,endpoint b s⟩

private theorem chosen_face (s : Bool) (i : Fin d.val) :
    Tile.chosen W H A (!s) (address d a b c s i) = (ports d a b c false (s,i)).val := by
  refine Cell.ext ?_ (Fin.forall_fin_two.mpr ⟨?_,?_⟩)
  · rw [Tile.chosen_tile]
    have h := Defect.Cell.ports_tile d a b c false s i
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h).symm) (congrArg Prod.snd h).symm
  · rw [Tile.chosen_coord,block_coord_zero,Defect.Cell.ports_x]
    change flip (!s) d.val i.val = ((if !s then i.rev else i).val : ℤ)
    cases s
    · change (d.val : ℤ)-1-i.val = (i.rev.val:ℤ)
      rw [Fin.val_rev]
      omega
    rfl
  rw [Tile.chosen_coord,block_coord_one,Defect.Cell.ports_y]
  change flip (!s) b.val (endpoint b s).val = (b.val : ℤ)-1
  cases s <;> simp [flip,endpoint]

theorem rim_mark (u v : E I) (s : Bool) :
    let e := faces d a b c false L n
    rim W H A (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j)))
      onlyTile s = marks d L g n u v s := by
  intro e
  funext i k
  change Fin d.val at i
  refine (congrFun (Tile.tag_chosen W H A 1
    (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j)))
    _ _ _ (chosen_face d a b c s i)) k).trans ?_
  simp only [Double.mark,Time.loop_map,Function.comp_def,e,Defect.Cell.faces_apply,marks]

private theorem only_weight (u v : E I) [NeZero (2*L+2*g)]
    (p : Pieces W H A n (2*L+2*g)) :
    let e := faces d a b c false L n
    let z := p onlyTile
    Balance.Heat.Board.Pillow.weight W H A (Time.loop L g (fun j => (e u.1 j,e v.1 j)) (fun j => (e u.2 j,e v.2 j)))
      p onlyTile = cylinder z * cover (marks d L g n u v false) (horizontal z false) *
        cover (marks d L g n u v true) (horizontal z true) := by
  have h₁ : (onlyTile.val.1+1,onlyTile.val.2) ∉ A := by decide
  have h₂ : (onlyTile.val.1 + -1,onlyTile.val.2) ∉ A := by decide
  have h₃ : (onlyTile.val.1,onlyTile.val.2+1) ∉ A := by decide
  have h₄ : (onlyTile.val.1,onlyTile.val.2 + -1) ∉ A := by decide
  intro e z
  rw [Balance.Heat.Board.Pillow.weight,xFace,dite_eq_right h₁,ite_eq_right h₂,yFace,dite_eq_right h₃,
    ite_eq_right h₄,rim_mark d a b c L g n u v true,rim_mark d a b c L g n u v false]
  unfold cylinder
  dsimp only [z]
  have h (w r s x y : ℝ) : w * (r*s) * (x*y) = w*s*r*y*x := by ring
  exact h _ _ _ _ _

theorem entry [NeZero (2*L+2*g)] (u v : E I) :
    matrix d a b c L g n u v =
      pairing (strip n (Tile.duration L g) d ^ b.val)
        (retain (marks d L g n u v false)) (retain (marks d L g n u v true)) := by
  let e := faces d a b c false L n
  let f : ((S).Site → Double.Column n (2*L+2*g)) ≃ Rect n (2*L+2*g) d b :=
    (pieces W H A).trans (Equiv.piUnique _)
  refine (Tile.relabelled S L g e u v).trans ?_
  refine Eq.trans ?_ (strip_cover n (Tile.duration L g) d b
    (marks d L g n u v false) (marks d L g n u v true)).symm
  refine Fintype.sum_equiv f _ _ fun x => ?_
  rw [columns_eq W H A,Fintype.prod_unique]
  exact only_weight d a b c L g n u v (pieces W H A x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Stretch.Single
end
