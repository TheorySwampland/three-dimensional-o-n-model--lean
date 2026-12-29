module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.One.Factor.Basic
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Mark.Payment

/-! The missing cell replaces its incident seams by idle and marked
boundary weights, leaving the same three-rectangle internal weight. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark

open Balance.Heat.Board Balance.Heat.Board.Space
open Balance.Heat.Board.Pillow (Active Pieces)
open scoped Classical

set_option synthInstance.maxSize 1024

variable (d a u c : ℕ+)

local notation "W" => Defect.Cell.split d a
local notation "H" => Defect.Cell.split u c
local notation "E" => Defect.Cell.tiles true
local notation "D" => Defect.Cell.board d a u c true

private theorem outside_product (f : ↥E → ℝ) :
    (∏ i, f i) = f xPart * (f yPart * f cornerPart) := by
  have hu : (Finset.univ : Finset ↥E) = {xPart, yPart, cornerPart} := by decide
  have hx : xPart ∉ ({yPart, cornerPart} : Finset ↥E) := by decide
  have hy : yPart ∉ ({cornerPart} : Finset ↥E) := by decide
  rw [hu, Finset.prod_insert hx, Finset.prod_insert hy, Finset.prod_singleton]

set_option maxHeartbeats 1800000 in
private theorem outside_weight {n : ℕ} {S : ℕ+}
    (p : Fin S.val → (D).Signs n 1) (v : Pieces W H E n S.val) (q : Bool → Label n S.val d)
    (h : ∀ s, Pillow.rim W H E p yPart (!s) = q s) :
    (∏ i, Pillow.weight W H E p v i) =
      singleBase d a u c (S := S) v * fill q (singleEnds d a u c v) := by
  have hxx : Pillow.xFace W H E v xPart =
      idle (vertical (v xPart) true) * idle (vertical (v xPart) false) := by
    have hn : (xPart.val.1 + 1, xPart.val.2) ∉ E := by decide
    have hp : (xPart.val.1 + -1, xPart.val.2) ∉ E := by decide
    rw [Pillow.xFace, dite_eq_right hn, ite_eq_right hp]
  have hxy : Pillow.xFace W H E v yPart =
      Space.join (vertical (v yPart) true) (vertical (v cornerPart) false) := by
    have hn : (yPart.val.1 + 1, yPart.val.2) ∈ E := by decide
    have hp : (yPart.val.1 + -1, yPart.val.2) ∈ E := by decide
    rw [Pillow.xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  have hxz : Pillow.xFace W H E v cornerPart =
      Space.join (vertical (v cornerPart) true) (vertical (v yPart) false) := by
    have hn : (cornerPart.val.1 + 1, cornerPart.val.2) ∈ E := by decide
    have hp : (cornerPart.val.1 + -1, cornerPart.val.2) ∈ E := by decide
    rw [Pillow.xFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  have hyx : Pillow.yFace W H E p v xPart =
      Space.join (horizontal (v xPart) true) (horizontal (v cornerPart) false) := by
    have hn : (xPart.val.1, xPart.val.2 + 1) ∈ E := by decide
    have hp : (xPart.val.1, xPart.val.2 + -1) ∈ E := by decide
    rw [Pillow.yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  have hyy : Pillow.yFace W H E p v yPart =
      cover (q false) (horizontal (v yPart) true) * cover (q true) (horizontal (v yPart) false) := by
    have hn : (yPart.val.1, yPart.val.2 + 1) ∉ E := by decide
    have hp : (yPart.val.1, yPart.val.2 + -1) ∉ E := by decide
    have ht : Pillow.rim W H E p yPart true = q false := h false
    have hf : Pillow.rim W H E p yPart false = q true := h true
    rw [Pillow.yFace, dite_eq_right hn, ite_eq_right hp, ht, hf]
    rfl
  have hyz : Pillow.yFace W H E p v cornerPart =
      Space.join (horizontal (v cornerPart) true) (horizontal (v xPart) false) := by
    have hn : (cornerPart.val.1, cornerPart.val.2 + 1) ∈ E := by decide
    have hp : (cornerPart.val.1, cornerPart.val.2 + -1) ∈ E := by decide
    rw [Pillow.yFace, dite_eq_left hn, ite_eq_left hp, mul_one]
    rfl
  rw [outside_product]
  simp only [Pillow.weight, hxx, hxy, hxz, hyx, hyy, hyz, singleBase, fill, singleEnds,
    Fintype.prod_bool, Bool.not_false, Bool.not_true]
  ac_rfl

set_option maxHeartbeats 1000000 in
theorem single_weight (L k n : ℕ) (A : ℕ+) (z : Record (Active d L n) A)
    (v : Pieces W H E n (A * span L k).val) :
    let e := Defect.Cell.faces d a u c true L n
    (∏ i, Pillow.weight W H E (stack A (span L k) (fun j => word L k e (z j))) v i) =
      singleBase d a u c (S := A * span L k) v *
        fill (signs d L k n A z) (singleEnds d a u c v) := by
  intro e
  exact outside_weight d a u c _ v (signs d L k n A z) (single_rim d a u c L k n A z)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Mark
end
