module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Charge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Stretch.Single.Entry
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Tile.Mark

/-! The outside single cell meets the two marked faces of the missing
rectangle. The bottom and top ends of the outside band face the
opposite ends of the missing rectangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board
open Balance.Heat.Board.Pillow (Active Block block_coord_zero block_coord_one)
open Balance.Heat.Board.Space (endpoint)
open Defect.Cell (tiles board ports faces)
open scoped Classical

set_option synthInstance.maxSize 1024

def xPart : ↥(tiles true) := ⟨(1, 0), by decide⟩

def yPart : ↥(tiles true) := ⟨(0, 1), by decide⟩

def cornerPart : ↥(tiles true) := ⟨(1, 1), by decide⟩

variable (d a u c : ℕ+)

local notation "W" => Defect.Cell.split d a
local notation "H" => Defect.Cell.split u c
local notation "E" => tiles true
local notation "D" => board d a u c true

private def address (s : Bool) (i : Fin d.val) : Block W H E :=
  ⟨yPart, i, endpoint c (!s)⟩

private theorem chosen_face (s : Bool) (i : Fin d.val) :
    Pillow.Tile.chosen W H E s (address d a u c s i) = (ports d a u c true (s, i)).val := by
  refine Pressure.Thermal.Cell.ext ?_ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
  · rw [Pillow.Tile.chosen_tile]
    have h := Defect.Cell.ports_tile d a u c true s i
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h).symm) (congrArg Prod.snd h).symm
  · rw [Pillow.Tile.chosen_coord, block_coord_zero, Defect.Cell.ports_x]
    change Pressure.Thermal.flip s d.val i.val = ((if s then i.rev else i).val : ℤ)
    cases s
    · rfl
    · change (d.val : ℤ) - 1 - i.val = (i.rev.val : ℤ)
      rw [Fin.val_rev]
      omega
  · rw [Pillow.Tile.chosen_coord, block_coord_one, Defect.Cell.ports_y]
    change Pressure.Thermal.flip s c.val (endpoint c (!s)).val = (c.val : ℤ) - 1
    cases s <;> simp [Pressure.Thermal.flip, endpoint]

set_option maxHeartbeats 1000000 in
theorem single_rim (L k n : ℕ) (A : ℕ+) (z : Fin A.val → Index (Active d L n × Active d L n))
    (s : Bool) :
    let e := faces d a u c true L n
    Pillow.rim W H E (stack A (span L k) (fun j => word L k e (z j))) yPart (!s) =
      fun i => stack A (span L k) (fun j =>
        Pressure.Thermal.Stretch.Single.marks d L (2 * k + 1) n (z j).1 (z j).2 s i) := by
  intro e
  funext i t
  change Fin d.val at i
  let p := stack A (span L k) (fun j => word L k e (z j))
  change Pillow.tag W H E 1 p (!(!s)) (address d a u c s i) t = _
  rw [Bool.not_not, Pillow.Tile.tag_chosen W H E 1 p s _ _ (chosen_face d a u c s i)]
  let read (q : (D).Signs n 1) := (D).mark n 1 q (ports d a u c true (s, i))
  have h := congrFun (stack_map A (span L k) read (fun j => word L k e (z j))) t
  change _ = read (p t) at h
  change read (p t) = _
  rw [← h]
  apply congrArg (fun w => stack A (span L k) w t)
  funext j time
  change Fin (2 * L + 2 * (2 * k + 1)) at time
  simp only [read, word, Double.mark, Time.loop_map, Function.comp_def, e,
    Defect.Cell.faces_apply, Pressure.Thermal.Stretch.Single.marks]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
