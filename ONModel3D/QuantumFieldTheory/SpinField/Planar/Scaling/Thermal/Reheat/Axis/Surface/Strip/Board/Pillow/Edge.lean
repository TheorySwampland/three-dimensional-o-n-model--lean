module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Seam
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Wall
import Mathlib.Tactic.Ring

/-! The thermal column weight is a product of rectangular weights joined along the retained edges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow

open Planar.Recovery.Plane.Balance
open Planar.Recovery.Plane.Balance.Heat.Board
open Planar.Recovery.Plane.Balance.Heat.Board.Pillow
open Planar.Recovery.Plane.Balance.Heat.Board.Space
  (Rect Line Label endpoint vertical horizontal Oriented)
open Strip.Board.Space
  (inside body cover idle join cylinder line_product oriented_body idle_comp
   cover_comp join_comp join_comm)
open scoped Classical

variable (β : Length.Band)

open Planar.Recovery.Plane.Pressure.Thermal.Pillow (Tile)
open Strip.Board.Double (across port)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) {n m : ℕ}

local notation "D" => surface W H keep

private theorem side_tag (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (s : Bool) (x : Block W H keep) :
    let a := if s then (D).rev (block W H keep x).val else (block W H keep x).val
    (D).side ((D).step j a) ≠ (D).side a →
      Strip.Board.Double.sideWeight β (D) n m j p u a = Strip.Board.Double.port β (tag W H keep j p s x) (u (block W H keep x)) := by
  intro a h
  let c : (D).Cut j := ⟨a,h⟩
  have hc : (D).bind j c = block W H keep x := by
    let b := block W H keep x
    have hb : (D).origin b.val = b := Subtype.ext ((D).origin_left b.property)
    change (D).origin a = b
    cases s
    · exact hb
    · exact ((D).origin_rev b.val).trans hb
  have ht : tag W H keep j p s x = fun t => (D).mark n j (p t) c := by
    change (if hh : (D).side ((D).step j a) ≠ (D).side a then
      (fun t => (D).mark n j (p t) ⟨a,hh⟩) else fun _ => none) = _
    rw [dite_eq_left h]
  rw [Strip.Board.Double.side_port β (D) n m j p u c,hc,ht]

theorem axis_eq (j : Fin 2) (p : Fin m → (D).Signs n j) (u : (D).Site → Double.Column n m)
    (x : Block W H keep) :
    let v := u ∘ block W H keep
    Strip.Board.Double.axis β (D) n m j p u (block W H keep x) =
      (match forward W H keep j x with
        | some y => Strip.Board.Double.across β (v x) (v y)
        | none => Strip.Board.Double.port β (tag W H keep j p false x) (v x)) *
      (if backward W H keep j x = none then Strip.Board.Double.port β (tag W H keep j p true x) (v x)
        else 1) := by
  intro v
  let b := block W H keep x
  have hp :
      Strip.Board.Double.sideWeight β (D) n m j p u b.val =
        match forward W H keep j x with
        | some y => Strip.Board.Double.across β (v x) (v y)
        | none => Strip.Board.Double.port β (tag W H keep j p false x) (v x) := by
    have hs := step_site W H keep j x
    cases h : forward W H keep j x with
    | some y =>
      rw [h] at hs
      exact Strip.Board.Double.side_across β (D) n m j p u b (block W H keep y) hs
    | none =>
      rw [h] at hs
      have hc : (D).side ((D).step j b.val) ≠ (D).side b.val := by
        rw [show (D).step j b.val = (D).rev b.val from hs,(D).flip,b.property]
        decide
      exact side_tag β W H keep j p u false x hc
  have hn :
      Strip.Board.Double.sideWeight β (D) n m j p u ((D).rev b.val) =
        if backward W H keep j x = none then Strip.Board.Double.port β (tag W H keep j p true x) (v x)
        else 1 := by
    have hs := step_backward W H keep j x
    cases h : backward W H keep j x with
    | some y =>
      rw [h] at hs
      rw [ite_eq_right (Option.some_ne_none y)]
      exact Strip.Board.Double.side_reverse β (D) n m j p u b (block W H keep y) hs
    | none =>
      rw [h] at hs
      have hc : (D).side ((D).step j ((D).rev b.val)) ≠ (D).side ((D).rev b.val) := by
        rw [show (D).step j ((D).rev b.val) = b.val from hs,(D).flip,b.property]
        decide
      rw [ite_eq_left rfl]
      exact side_tag β W H keep j p u true x hc
  exact congrArg₂ (· * ·) hp hn

def outgoing (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (x : Block W H keep) : ℝ :=
  match forward W H keep j x with
  | some y => across β (u (block W H keep x)) (u (block W H keep y))
  | none => port β (tag W H keep j p false x) (u (block W H keep x))

def incoming (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (x : Block W H keep) : ℝ :=
  if backward W H keep j x = none then
    port β (tag W H keep j p true x) (u (block W H keep x))
  else 1

theorem axis_edges (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (x : Block W H keep) :
    Strip.Board.Double.axis β (D) n m j p u (block W H keep x) =
      outgoing β W H keep j p u x * incoming β W H keep j p u x :=
  axis_eq β W H keep j p u x

theorem edges_x (p : Fin m → (D).Signs n 0) (u : (D).Site → Double.Column n m)
    (a : ↥keep) (j : Fin (H a.val.2).val) :
    (∏ i, Strip.Board.Double.axis β (D) n m 0 p u (block W H keep ⟨a,i,j⟩)) =
      inside β (w := W a.val.1) (fun i => pieces W H keep u a i j) *
        outgoing β W H keep 0 p u ⟨a,endpoint (W a.val.1) true,j⟩ *
        incoming β W H keep 0 p u ⟨a,0,j⟩ := by
  simp only [axis_edges]
  refine line_product β _ (fun i => outgoing β W H keep 0 p u ⟨a,i,j⟩)
    (fun i => incoming β W H keep 0 p u ⟨a,i,j⟩) ?_ ?_
  · intro i hi
    rw [outgoing,forward_x_inner W H keep a i j hi]
    rfl
  · intro i hi
    exact ite_eq_right fun hn => hi ((backward_none_iff W H keep 0 ⟨a,i,j⟩).mp hn).1

theorem edges_y (p : Fin m → (D).Signs n 1) (u : (D).Site → Double.Column n m)
    (a : ↥keep) (i : Fin (W a.val.1).val) :
    (∏ j, Strip.Board.Double.axis β (D) n m 1 p u (block W H keep ⟨a,i,j⟩)) =
      inside β (pieces W H keep u a i) *
        outgoing β W H keep 1 p u ⟨a,i,endpoint (H a.val.2) true⟩ *
        incoming β W H keep 1 p u ⟨a,i,0⟩ := by
  simp only [axis_edges]
  refine line_product β _ (fun j => outgoing β W H keep 1 p u ⟨a,i,j⟩)
    (fun j => incoming β W H keep 1 p u ⟨a,i,j⟩) ?_ ?_
  · intro j hj
    rw [outgoing,forward_y_inner W H keep a i j hj]
    rfl
  · intro j hj
    exact ite_eq_right fun hn => hj ((backward_none_iff W H keep 1 ⟨a,i,j⟩).mp hn).1

def xFace (v : Pieces W H keep n m) (a : ↥keep) : ℝ :=
  (if h : (a.val.1+1,a.val.2) ∈ keep then
    Strip.Board.Space.join β (vertical (v a) true) (vertical (v ⟨_,h⟩) false)
  else idle β (vertical (v a) true)) *
  (if (a.val.1 + -1,a.val.2) ∈ keep then 1 else idle β (vertical (v a) false))

def yFace (p : Fin m → (D).Signs n 1) (v : Pieces W H keep n m) (a : ↥keep) : ℝ :=
  (if h : (a.val.1,a.val.2+1) ∈ keep then
    Strip.Board.Space.join β (horizontal (v a) true) (horizontal (v ⟨_,h⟩) false)
  else cover β (rim W H keep p a true) (horizontal (v a) true)) *
  (if (a.val.1,a.val.2 + -1) ∈ keep then 1 else
    cover β (rim W H keep p a false) (horizontal (v a) false))

theorem xFace_eq (u : (D).Site → Double.Column n m) (a : ↥keep) :
    (∏ j, outgoing β W H keep 0 (fun _ => none) u ⟨a,endpoint (W a.val.1) true,j⟩) *
    (∏ j, incoming β W H keep 0 (fun _ => none) u ⟨a,0,j⟩) = xFace β W H keep (pieces W H keep u) a := by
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
    (∏ i, outgoing β W H keep 1 p u ⟨a,i,endpoint (H a.val.2) true⟩) *
    (∏ i, incoming β W H keep 1 p u ⟨a,i,0⟩) = yFace β W H keep p (pieces W H keep u) a := by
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
  body β (v a) * xFace β W H keep v a * yFace β W H keep p v a

theorem columns_eq (p : Fin m → (D).Signs n 1) (u : (D).Site → Double.Column n m) :
    Strip.Board.Double.columns β (D) n m p u = ∏ a, weight β W H keep p (pieces W H keep u) a := by
  rw [Strip.Board.Double.columns,← (block W H keep).prod_comp,Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fintype.prod_prod_type]
  simp only [Finset.prod_mul_distrib]
  have hx :
      (∏ i, ∏ j, Strip.Board.Double.axis β (D) n m 0 (fun _ => none) u (block W H keep ⟨a,i,j⟩)) =
      (∏ j, ∏ i, Strip.Board.Double.axis β (D) n m 0 (fun _ => none) u (block W H keep ⟨a,i,j⟩)) := Finset.prod_comm
  rw [hx,weight,body,← xFace_eq,← yFace_eq]
  simp only [edges_x,edges_y,Finset.prod_mul_distrib]
  have hu (i : Fin (W a.val.1).val) (j : Fin (H a.val.2).val) :
      u (block W H keep ⟨a,i,j⟩) = pieces W H keep u a i j := rfl
  simp only [hu]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Strip.Board.Pillow
end
