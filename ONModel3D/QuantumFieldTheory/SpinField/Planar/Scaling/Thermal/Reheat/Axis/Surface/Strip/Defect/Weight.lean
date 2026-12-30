module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow.Edge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Payment
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.One.Factor

/-! The outside faces of one marked cell pay for its idle and active boundaries. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark

open Equator.Loop.Time.Light
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Space (Rect Line Label vertical horizontal endpoint)
open Strip.Board.Space (inside body cover idle join cylinder line_product)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Defect
open Planar.Recovery.Plane.Defect.Mark
  (singleEnds xPart yPart cornerPart span stack word Record signs single_rim outside_product)
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow (Active Pieces)

set_option synthInstance.maxSize 1024

variable (d a u c : ℕ+)

local notation "W" => Cell.split d a
local notation "H" => Cell.split u c
local notation "E" => Cell.tiles true
local notation "D" => Cell.board d a u c true

set_option maxHeartbeats 1800000 in
private theorem outside_weight {n : ℕ} {S : ℕ+}
    (p : Fin S.val → (D).Signs n 1) (v : Pieces W H E n S.val) (q : Bool → Label n S.val d)
    (h : ∀ s, Pillow.rim W H E p yPart (!s) = q s) :
    (∏ i, Strip.Board.Pillow.weight β W H E p v i) =
      singleBase β d a u c (S := S) v * fill β q (singleEnds d a u c v) := by
  have hxx : Strip.Board.Pillow.xFace β W H E v xPart =
      idle β (vertical (v xPart) true) * idle β (vertical (v xPart) false) := by
    have hn : (xPart.val.1 + 1, xPart.val.2) ∉ E := by decide
    have hp : (xPart.val.1 + -1, xPart.val.2) ∉ E := by decide
    rw [Strip.Board.Pillow.xFace, dite_eq_right hn, ite_eq_right hp]
  have hxy : Strip.Board.Pillow.xFace β W H E v yPart =
      join β (vertical (v yPart) true) (vertical (v cornerPart) false) := by
    have hn : (yPart.val.1 + 1, yPart.val.2) ∈ E := by decide
    have hp : (yPart.val.1 + -1, yPart.val.2) ∈ E := by decide
    rw [Strip.Board.Pillow.xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  have hxz : Strip.Board.Pillow.xFace β W H E v cornerPart =
      join β (vertical (v cornerPart) true) (vertical (v yPart) false) := by
    have hn : (cornerPart.val.1 + 1, cornerPart.val.2) ∈ E := by decide
    have hp : (cornerPart.val.1 + -1, cornerPart.val.2) ∈ E := by decide
    rw [Strip.Board.Pillow.xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  have hyx : Strip.Board.Pillow.yFace β W H E p v xPart =
      join β (horizontal (v xPart) true) (horizontal (v cornerPart) false) := by
    have hn : (xPart.val.1, xPart.val.2 + 1) ∈ E := by decide
    have hp : (xPart.val.1, xPart.val.2 + -1) ∈ E := by decide
    rw [Strip.Board.Pillow.yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  have hyy : Strip.Board.Pillow.yFace β W H E p v yPart =
      cover β (q false) (horizontal (v yPart) true) * cover β (q true) (horizontal (v yPart) false) := by
    have hn : (yPart.val.1, yPart.val.2 + 1) ∉ E := by decide
    have hp : (yPart.val.1, yPart.val.2 + -1) ∉ E := by decide
    have ht : Pillow.rim W H E p yPart true = q false := h false
    have hf : Pillow.rim W H E p yPart false = q true := h true
    rw [Strip.Board.Pillow.yFace, dite_eq_right hn, ite_eq_right hp, ht, hf]
    rfl
  have hyz : Strip.Board.Pillow.yFace β W H E p v cornerPart =
      join β (horizontal (v cornerPart) true) (horizontal (v xPart) false) := by
    have hn : (cornerPart.val.1, cornerPart.val.2 + 1) ∈ E := by decide
    have hp : (cornerPart.val.1, cornerPart.val.2 + -1) ∈ E := by decide
    rw [Strip.Board.Pillow.yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  rw [outside_product]
  simp only [Strip.Board.Pillow.weight, hxx, hxy, hxz, hyx, hyy, hyz, singleBase, fill, singleEnds,
    Fintype.prod_bool, Bool.not_false, Bool.not_true]
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem single_weight (L k n : ℕ) (A : ℕ+) (z : Record (Active d L n) A)
    (v : Pieces W H E n (A * span L k).val) :
    let e := Cell.faces d a u c true L n
    (∏ i, Strip.Board.Pillow.weight β W H E (stack A (span L k) (fun j => word L k e (z j))) v i) =
      singleBase β d a u c (S := A * span L k) v *
        fill β (signs d L k n A z) (singleEnds d a u c v) := by
  intro e
  exact outside_weight β d a u c _ v (signs d L k n A z) (single_rim d a u c L k n A z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Defect.Mark
end
