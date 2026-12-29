module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Space.Rect

/-! Cut a physical column assignment into rectangular arrays.
Only the last position carries the outgoing face and only the
first position can carry an unpaired incoming edge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal.Pillow (Tile target)
open Double Space

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) {n m : ℕ}

local notation "D" => surface W H keep

abbrev Pieces (n m : ℕ) :=
  (p : ↥keep) → Rect n m (W p.val.1) (H p.val.2)

def pieces : ((D).Site → Double.Column n m) ≃ Pieces W H keep n m where
  toFun u p i j := u (block W H keep ⟨p,i,j⟩)
  invFun v a :=
    let x := (block W H keep).symm a
    v x.1 x.2.1 x.2.2
  left_inv u := by
    funext a
    simp
  right_inv v := by
    funext p i j
    exact congrArg (fun x : Block W H keep => v x.1 x.2.1 x.2.2)
      ((block W H keep).symm_apply_apply ⟨p,i,j⟩)

def outgoing (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (x : Block W H keep) : ℝ :=
  match forward W H keep j x with
  | some y => across (u (block W H keep x)) (u (block W H keep y))
  | none => port (tag W H keep j p false x) (u (block W H keep x))

def incoming (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (x : Block W H keep) : ℝ :=
  if backward W H keep j x = none then
    port (tag W H keep j p true x) (u (block W H keep x))
  else 1

theorem axis_edges (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (x : Block W H keep) :
    (D).axis n m j p u (block W H keep x) =
      outgoing W H keep j p u x * incoming W H keep j p u x :=
  axis_eq W H keep j p u x

theorem edges_x (p : Fin m → (D).Signs n 0) (u : (D).Site → Double.Column n m)
    (a : ↥keep) (j : Fin (H a.val.2).val) :
    (∏ i, (D).axis n m 0 p u (block W H keep ⟨a,i,j⟩)) =
      inside (w := W a.val.1) (fun i => pieces W H keep u a i j) *
        outgoing W H keep 0 p u ⟨a,endpoint (W a.val.1) true,j⟩ *
        incoming W H keep 0 p u ⟨a,0,j⟩ := by
  simp only [axis_edges]
  refine line_product _ (fun i => outgoing W H keep 0 p u ⟨a,i,j⟩)
    (fun i => incoming W H keep 0 p u ⟨a,i,j⟩) ?_ ?_
  · intro i hi
    rw [outgoing,forward_x_inner W H keep a i j hi]
    rfl
  · intro i hi
    exact ite_eq_right fun hn => hi ((backward_none_iff W H keep 0 ⟨a,i,j⟩).mp hn).1

theorem edges_y (p : Fin m → (D).Signs n 1) (u : (D).Site → Double.Column n m)
    (a : ↥keep) (i : Fin (W a.val.1).val) :
    (∏ j, (D).axis n m 1 p u (block W H keep ⟨a,i,j⟩)) =
      inside (pieces W H keep u a i) *
        outgoing W H keep 1 p u ⟨a,i,endpoint (H a.val.2) true⟩ *
        incoming W H keep 1 p u ⟨a,i,0⟩ := by
  simp only [axis_edges]
  refine line_product _ (fun j => outgoing W H keep 1 p u ⟨a,i,j⟩)
    (fun j => incoming W H keep 1 p u ⟨a,i,j⟩) ?_ ?_
  · intro j hj
    rw [outgoing,forward_y_inner W H keep a i j hj]
    rfl
  · intro j hj
    exact ite_eq_right fun hn => hj ((backward_none_iff W H keep 1 ⟨a,i,j⟩).mp hn).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
