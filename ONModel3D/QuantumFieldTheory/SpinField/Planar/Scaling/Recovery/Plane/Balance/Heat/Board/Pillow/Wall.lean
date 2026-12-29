module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Edges
import Mathlib.Tactic.Ring

/-! Join the retained rectangles along all positive spatial edges.
Only a genuinely missing neighbour produces a boundary weight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal.Pillow (Tile target)
open Double Space

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) {n m : ℕ}

local notation "D" => surface W H keep

def xFace (v : Pieces W H keep n m) (a : ↥keep) : ℝ :=
  (if h : (a.val.1+1,a.val.2) ∈ keep then
    Space.join (vertical (v a) true) (vertical (v ⟨_,h⟩) false)
  else idle (vertical (v a) true)) *
  (if (a.val.1 + -1,a.val.2) ∈ keep then 1 else idle (vertical (v a) false))

def rim (p : Fin m → (D).Signs n 1) (a : ↥keep) (s : Bool) : Label n m (W a.val.1) :=
  fun i => tag W H keep 1 p (!s) ⟨a,i,endpoint (H a.val.2) s⟩

def yFace (p : Fin m → (D).Signs n 1) (v : Pieces W H keep n m) (a : ↥keep) : ℝ :=
  (if h : (a.val.1,a.val.2+1) ∈ keep then
    Space.join (horizontal (v a) true) (horizontal (v ⟨_,h⟩) false)
  else cover (rim W H keep p a true) (horizontal (v a) true)) *
  (if (a.val.1,a.val.2 + -1) ∈ keep then 1 else
    cover (rim W H keep p a false) (horizontal (v a) false))

theorem endpoint_last (w : ℕ+) : w.val ≤ (endpoint w true).val + 1 := by
  change w.val ≤ w.val - 1 + 1
  have := w.pos
  omega

theorem xFace_eq (u : (D).Site → Double.Column n m) (a : ↥keep) :
    (∏ j, outgoing W H keep 0 (fun _ => none) u ⟨a,endpoint (W a.val.1) true,j⟩) *
    (∏ j, incoming W H keep 0 (fun _ => none) u ⟨a,0,j⟩) = xFace W H keep (pieces W H keep u) a := by
  unfold xFace
  apply congrArg₂ (· * ·)
  · by_cases h : (a.val.1+1,a.val.2) ∈ keep
    · rw [dite_eq_left h]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [outgoing,forward_x_next _ _ _ _ _ _ (endpoint_last _) h]
      rfl
    · rw [dite_eq_right h]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [outgoing,(forward_none_iff W H keep 0 ⟨a,endpoint (W a.val.1) true,j⟩).mpr ⟨endpoint_last _,h⟩,tag_none]
      rfl
  · by_cases h : (a.val.1 + -1,a.val.2) ∈ keep
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun j _ => ite_eq_right fun hn =>
        ((backward_none_iff W H keep 0 ⟨a,0,j⟩).mp hn).2 h
    · rw [ite_eq_right h]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [incoming,ite_eq_left ((backward_none_iff W H keep 0 ⟨a,0,j⟩).mpr ⟨rfl,h⟩),tag_none]
      rfl

theorem yFace_eq (p : Fin m → (D).Signs n 1) (u : (D).Site → Double.Column n m) (a : ↥keep) :
    (∏ i, outgoing W H keep 1 p u ⟨a,i,endpoint (H a.val.2) true⟩) *
    (∏ i, incoming W H keep 1 p u ⟨a,i,0⟩) = yFace W H keep p (pieces W H keep u) a := by
  unfold yFace
  apply congrArg₂ (· * ·)
  · by_cases h : (a.val.1,a.val.2+1) ∈ keep
    · rw [dite_eq_left h]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [outgoing,forward_y_next _ _ _ _ _ _ (endpoint_last _) h]
      rfl
    · rw [dite_eq_right h]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [outgoing,(forward_none_iff W H keep 1 ⟨a,i,endpoint (H a.val.2) true⟩).mpr ⟨endpoint_last _,h⟩]
      rfl
  · by_cases h : (a.val.1,a.val.2 + -1) ∈ keep
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun i _ => ite_eq_right fun hn =>
        ((backward_none_iff W H keep 1 ⟨a,i,0⟩).mp hn).2 h
    · rw [ite_eq_right h]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [incoming,ite_eq_left ((backward_none_iff W H keep 1 ⟨a,i,0⟩).mpr ⟨rfl,h⟩)]
      rfl

variable [NeZero m]

def weight (p : Fin m → (D).Signs n 1) (v : Pieces W H keep n m) (a : ↥keep) : ℝ :=
  body (v a) * xFace W H keep v a * yFace W H keep p v a

theorem columns_eq (p : Fin m → (D).Signs n 1) (u : (D).Site → Double.Column n m) :
    (D).columns n m p u = ∏ a, weight W H keep p (pieces W H keep u) a := by
  rw [columns,← (block W H keep).prod_comp,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_mul_distrib]
  have hx :
      (∏ i, ∏ j, (D).axis n m 0 (fun _ => none) u (block W H keep ⟨a,i,j⟩)) =
      (∏ j, ∏ i, (D).axis n m 0 (fun _ => none) u (block W H keep ⟨a,i,j⟩)) := Finset.prod_comm
  rw [hx,weight,body,← xFace_eq,← yFace_eq]
  simp only [edges_x,edges_y,Finset.prod_mul_distrib]
  have hu (i : Fin (W a.val.1).val) (j : Fin (H a.val.2).val) :
      u (block W H keep ⟨a,i,j⟩) = pieces W H keep u a i j := rfl
  simp only [hu]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
