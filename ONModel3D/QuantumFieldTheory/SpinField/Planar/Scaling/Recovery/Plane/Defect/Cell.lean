module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Labels
import Mathlib.Data.Fin.Rev

/-! Label the two active faces of a single rectangular hole in a large periodic board. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Cell


open Pressure.Thermal.Pillow (Tile shape target)
open Balance.Heat.Board.Pillow (surface Active)
open Balance.Heat.Board.Pillow.Port (Boundary boundary)
open Scaling.Equator.Loop.Time.Light.Slab

abbrev size : ℕ+ := ⟨2,by decide⟩

@[expose] def split (d a : ℕ+) (i : ZMod size.val) : ℕ+ := if i = 0 then d else a

@[expose] def tiles (outside : Bool) : Finset (Tile size) :=
  if outside then {(0,0)}ᶜ else {(0,0)}

abbrev board (d a u c : ℕ+) (outside : Bool) :=
  surface (split d a) (split u c) (tiles outside)

@[expose] def edge (outside side : Bool) : Tile size × Bool :=
  if outside then ((0,1),side) else ((0,0),!side)

private theorem source_mem : ∀ o s, (edge o s).1 ∈ tiles o := by decide
private theorem source_cut : ∀ o s, target 1 true (edge o s).2 (edge o s).1 ∉ tiles o := by decide
private theorem cover : ∀ o p s, p ∈ tiles o → target 1 true s p ∉ tiles o →
    ∃ y, edge o y = (p,s) := by decide
private theorem unique : ∀ o, Function.Injective (edge o) := by decide

private def flag (o s : Bool) : Boundary (tiles o) :=
  ⟨(⟨(edge o s).1,source_mem o s⟩,(edge o s).2),source_cut o s⟩

private def flags (o : Bool) : Bool ≃ Boundary (tiles o) :=
  Equiv.ofBijective (flag o) ⟨by
    intro s t h
    apply unique o
    exact congrArg (fun p : Boundary (tiles o) => (p.val.1.val,p.val.2)) h, by
    intro p
    obtain ⟨s,hs⟩ := cover o p.val.1.val p.val.2 p.val.1.property p.property
    have hy : (edge o s).2 = p.val.2 := congrArg Prod.snd hs
    exact ⟨s,Subtype.ext (Prod.ext (Subtype.ext (congrArg Prod.fst hs)) hy)⟩⟩

variable (d a u c : ℕ+) (o : Bool)

private theorem width (s : Bool) :
    shape (split d a) (split u c) (tiles o) (flag o s).val 0 = d := by
  change split d a (edge o s).1.1 = d
  cases o <;> exact ite_eq_left rfl

private def orient (s : Bool) : Equiv.Perm (Fin d.val) :=
  if s then Fin.revPerm else Equiv.refl _

def ports : (Bool × Fin d.val) ≃ (board d a u c o).Cut 1 :=
  (Equiv.sigmaEquivProd Bool (Fin d.val)).symm.trans <|
    (Equiv.sigmaCongr (flags o) (fun s =>
      (orient d (edge o s).2).trans
        (finCongr (congrArg (fun m : ℕ+ => m.val) (width d a u c o s).symm)))).trans
      (boundary (split d a) (split u c) (tiles o))

theorem ports_tile (s : Bool) (i : Fin d.val) :
    let x := (ports d a u c o (s,i)).val
    (x.tile.1.val,x.tile.2) = edge o s := by rfl

theorem ports_x (s : Bool) (i : Fin d.val) :
    (ports d a u c o (s,i)).val.coord 0 = (if (edge o s).2 then i.rev else i).val := by
  change ((orient d (edge o s).2 i).val : ℤ) = _
  cases h : (edge o s).2 <;> rfl

theorem ports_y (s : Bool) (i : Fin d.val) :
    (ports d a u c o (s,i)).val.coord 1 = ((if o then c else u).val : ℤ)-1 := by
  change ((split u c (edge o s).1.2).val : ℤ)-1 = _
  cases o
  · have he : split u c (edge false s).1.2 = u := ite_eq_left rfl
    rw [he]
    rfl
  · have he : split u c (edge true s).1.2 = c := ite_eq_right (show (1 : ZMod size.val) ≠ 0 from by decide)
    rw [he]
    rfl

def faces (L n : ℕ) : (Active d L n × Active d L n) ≃ (Fin L → (board d a u c o).Ports n 1) :=
  (Equiv.boolArrowEquivProd _).symm.trans
    { toFun := fun f k y =>
        let p := (ports d a u c o).symm y
        f p.1 k p.2
      invFun := fun f s k i => f k (ports d a u c o (s,i))
      left_inv := by
        intro f
        funext s k i
        change (let p := (ports d a u c o).symm (ports d a u c o (s,i)); f p.1 k p.2) = _
        rw [Equiv.symm_apply_apply]
      right_inv := by
        intro f
        funext k y
        change f k (ports d a u c o ((ports d a u c o).symm y)) = _
        rw [Equiv.apply_symm_apply] }

theorem faces_apply (L n : ℕ) (x : Active d L n × Active d L n) (k : Fin L)
    (s : Bool) (i : Fin d.val) : faces d a u c o L n x k (ports d a u c o (s,i)) =
      (if s then x.2 else x.1) k i := by
  simp [faces,Equiv.boolArrowEquivProd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Cell
end
