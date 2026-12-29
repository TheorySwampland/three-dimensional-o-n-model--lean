module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Mark
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Port

/-! The active y marks at the physical ends of the holes and gaps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile

open Pressure.Thermal (Cell flip)
open Pressure.Thermal.Pillow (alternate four target)

private def chosen {N : ℕ+} (W H : ZMod N.val → ℕ+)
    (keep : Finset (Pressure.Thermal.Pillow.Tile N)) (s : Bool) (x : Block W H keep) :
    Cell (Pressure.Thermal.Pillow.shape W H keep) :=
  if s then (surface W H keep).rev (block W H keep x).val else (block W H keep x).val

private theorem chosen_tile {N : ℕ+} (W H : ZMod N.val → ℕ+)
    (keep : Finset (Pressure.Thermal.Pillow.Tile N)) (s : Bool) (x : Block W H keep) :
    (chosen W H keep s x).tile = (x.1,s) := by
  cases s <;> rfl

private theorem chosen_coord {N : ℕ+} (W H : ZMod N.val → ℕ+)
    (keep : Finset (Pressure.Thermal.Pillow.Tile N)) (s : Bool) (x : Block W H keep) (j : Fin 2) :
    (chosen W H keep s x).coord j =
      flip s (Pressure.Thermal.Pillow.shape W H keep (x.1,false) j).val
        ((block W H keep x).val.coord j) := by
  cases s <;> rfl

private theorem tag_chosen {N : ℕ+} (W H : ZMod N.val → ℕ+)
    (keep : Finset (Pressure.Thermal.Pillow.Tile N)) {n m : ℕ} (j : Fin 2)
    (p : Fin m → (surface W H keep).Signs n j) (s : Bool) (x : Block W H keep)
    (u : (surface W H keep).Cut j) (hu : chosen W H keep s x = u.val) :
    tag W H keep j p s x = fun k => (surface W H keep).mark n j (p k) u := by
  let D := surface W H keep
  let a := chosen W H keep s x
  change (if h : D.side (D.step j a) ≠ D.side a then
    fun k => D.mark n j (p k) ⟨a,h⟩ else fun _ => none) = _
  change a = u.val at hu
  rw [hu, dite_eq_left u.property]

variable (d a b c : ℕ+)

local notation "W" => alternate d a
local notation "H" => alternate b c

def insideBlock (s r t : Bool) (i : Fin d.val) : Block W H four :=
  ⟨hole r t, turn t d a i, turn r b c (if s then 0 else Fin.rev 0)⟩

def outsideBlock (s r t : Bool) (i : Fin d.val) : Block W H fourᶜ :=
  ⟨gap s t, turn t d a i, turnOdd s b c (if r then Fin.rev 0 else 0)⟩

private theorem transverse_eq (t side : Bool) (i : Fin d.val) :
    Port.transverse t side i =
      if side then (if t then i.rev else i).rev else (if t then i.rev else i) := by
  cases t <;> cases side <;> rfl

private theorem transverse_coord (t side : Bool) (i : Fin d.val) :
    flip side (W (even t)).val (turn t d a i).val = (Port.transverse t side i).val := by
  rw [turn_val, alternate_even, transverse_eq]
  cases side
  · rfl
  · have h := (if t then i.rev else i).isLt
    change (d.val : ℤ) - 1 - (if t then i.rev else i).val = ((if t then i.rev else i).rev).val
    rw [Fin.val_rev]
    omega

private theorem inside_end (s r : Bool) :
    flip (Bool.xor s r) (H (even r)).val (turn r b c (if s then 0 else Fin.rev 0)).val =
      (b.val : ℤ) - 1 := by
  rw [turn_val, alternate_even]
  cases s <;> cases r <;> simp [Pressure.Thermal.flip]

private theorem outside_end (s r : Bool) :
    flip (!(Bool.xor s r)) (H (odd s)).val (turnOdd s b c (if r then Fin.rev 0 else 0)).val =
      (c.val : ℤ) - 1 := by
  rw [turnOdd_val, alternate_odd]
  cases s <;> cases r <;> simp [Pressure.Thermal.flip]

private theorem target_gap (s r t : Bool) :
    target 1 true (Bool.xor s r) (Port.hole r t) = (gap s t).val := by
  cases s <;> cases r <;> cases t <;> decide

private theorem inside_cell (s r t : Bool) (i : Fin d.val) :
    chosen W H four (Bool.xor s r) (insideBlock d a b c s r t i) =
      (Port.inside d a b c (s,r,t,i)).val := by
  refine Cell.ext ?_ (Fin.forall_fin_two.mpr ⟨?_,?_⟩)
  · rw [chosen_tile]
    have h := Port.inside_tile d a b c s r t i
    have htile := congrArg Prod.fst h
    have hside := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext htile.symm) hside.symm
  · rw [chosen_coord, block_coord_zero, Port.inside_transverse]
    exact transverse_coord d a t (Bool.xor s r) i
  · rw [chosen_coord, block_coord_one, Port.inside_last]
    exact inside_end b c s r

private theorem outside_cell (s r t : Bool) (i : Fin d.val) :
    chosen W H fourᶜ (!(Bool.xor s r)) (outsideBlock d a b c s r t i) =
      (Port.outside d a b c (s,r,t,i)).val := by
  refine Cell.ext ?_ (Fin.forall_fin_two.mpr ⟨?_,?_⟩)
  · rw [chosen_tile]
    have h := Port.outside_tile d a b c s r t i
    have htile := congrArg Prod.fst h
    have hside := congrArg Prod.snd h
    exact Prod.ext (Subtype.ext (htile.trans (target_gap s r t)).symm) hside.symm
  · rw [chosen_coord, block_coord_zero, Port.outside_transverse]
    exact transverse_coord d a t (!(Bool.xor s r)) i
  · rw [chosen_coord, block_coord_one, Port.outside_last]
    exact outside_end b c s r

theorem inside_tag {m n : ℕ} (p : Fin m → (surface W H four).Signs n 1)
    (s r t : Bool) (i : Fin d.val) :
    tag W H four 1 p (Bool.xor s r) (insideBlock d a b c s r t i) =
      fun k => (surface W H four).mark n 1 (p k) (Port.inside d a b c (s,r,t,i)) :=
  tag_chosen W H four 1 p _ _ _ (inside_cell d a b c s r t i)

theorem outside_tag {m n : ℕ} (p : Fin m → (surface W H fourᶜ).Signs n 1)
    (s r t : Bool) (i : Fin d.val) :
    tag W H fourᶜ 1 p (!(Bool.xor s r)) (outsideBlock d a b c s r t i) =
      fun k => (surface W H fourᶜ).mark n 1 (p k) (Port.outside d a b c (s,r,t,i)) :=
  tag_chosen W H fourᶜ 1 p _ _ _ (outside_cell d a b c s r t i)

theorem inside_mark (L g n : ℕ) (u v x y : Optimize.F (Active d L n))
    (s r t : Bool) (i : Fin d.val) (k : Fin (2*L+2*g)) :
    let E := innerLabels d a b c L n
    tag W H four 1 (Time.loop L g (fun j => (E u j,E x j)) (fun j => (E v j,E y j)))
        (Bool.xor s r) (insideBlock d a b c s r t i) k =
      Time.loop L g (fun j => (pick u s r t j i,pick x s r t j i))
        (fun j => (pick v s r t j i,pick y s r t j i)) k := by
  dsimp only
  rw [inside_tag]
  exact mark_apply _ d L g n (Port.inside d a b c) u v x y s r t i k

theorem outside_mark (L g n : ℕ) (u v x y : Optimize.F (Active d L n))
    (s r t : Bool) (i : Fin d.val) (k : Fin (2*L+2*g)) :
    let E := outerLabels d a b c L n
    tag W H fourᶜ 1 (Time.loop L g (fun j => (E u j,E x j)) (fun j => (E v j,E y j)))
        (!(Bool.xor s r)) (outsideBlock d a b c s r t i) k =
      Time.loop L g (fun j => (pick u s r t j i,pick x s r t j i))
        (fun j => (pick v s r t j i,pick y s r t j i)) k := by
  dsimp only
  rw [outside_tag]
  exact mark_apply _ d L g n (Port.outside d a b c) u v x y s r t i k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow.Tile
end
