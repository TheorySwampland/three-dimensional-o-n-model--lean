module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Double.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Block.Reverse

/-! A physical forward edge contributes its ordinary bond or an opening.
The reverse edge contributes only when the backward neighbour is absent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal.Pillow (Tile)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N)) {n m : ℕ}

local notation "D" => surface W H keep

def tag (j : Fin 2) (p : Fin m → (D).Signs n j) (s : Bool) (x : Block W H keep) :
    Double.Pattern n m :=
  let a := if s then (D).rev (block W H keep x).val else (block W H keep x).val
  if h : (D).side ((D).step j a) ≠ (D).side a then
    fun t => (D).mark n j (p t) ⟨a,h⟩
  else fun _ => none

@[simp] theorem tag_none (j : Fin 2) (s : Bool) (x : Block W H keep) :
    tag W H keep (n := n) (m := m) j (fun _ => none) s x = fun _ => none := by
  simp [tag,Double.mark]

private theorem side_tag (j : Fin 2) (p : Fin m → (D).Signs n j)
    (u : (D).Site → Double.Column n m) (s : Bool) (x : Block W H keep) :
    let a := if s then (D).rev (block W H keep x).val else (block W H keep x).val
    (D).side ((D).step j a) ≠ (D).side a →
      (D).sideWeight n m j p u a = Double.port (tag W H keep j p s x) (u (block W H keep x)) := by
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
  rw [(D).side_port n m j p u c,hc,ht]

theorem axis_eq (j : Fin 2) (p : Fin m → (D).Signs n j) (u : (D).Site → Double.Column n m)
    (x : Block W H keep) :
    let v := u ∘ block W H keep
    (D).axis n m j p u (block W H keep x) =
      (match forward W H keep j x with
        | some y => Double.across (v x) (v y)
        | none => Double.port (tag W H keep j p false x) (v x)) *
      (if backward W H keep j x = none then Double.port (tag W H keep j p true x) (v x)
        else 1) := by
  intro v
  let b := block W H keep x
  have hp :
      (D).sideWeight n m j p u b.val =
        match forward W H keep j x with
        | some y => Double.across (v x) (v y)
        | none => Double.port (tag W H keep j p false x) (v x) := by
    have hs := step_site W H keep j x
    cases h : forward W H keep j x with
    | some y =>
      rw [h] at hs
      exact (D).side_across n m j p u b (block W H keep y) hs
    | none =>
      rw [h] at hs
      have hc : (D).side ((D).step j b.val) ≠ (D).side b.val := by
        rw [show (D).step j b.val = (D).rev b.val from hs,(D).flip,b.property]
        decide
      exact side_tag W H keep j p u false x hc
  have hn :
      (D).sideWeight n m j p u ((D).rev b.val) =
        if backward W H keep j x = none then Double.port (tag W H keep j p true x) (v x)
        else 1 := by
    have hs := step_backward W H keep j x
    cases h : backward W H keep j x with
    | some y =>
      rw [h] at hs
      rw [ite_eq_right (Option.some_ne_none y)]
      exact (D).side_reverse n m j p u b (block W H keep y) hs
    | none =>
      rw [h] at hs
      have hc : (D).side ((D).step j ((D).rev b.val)) ≠ (D).side ((D).rev b.val) := by
        rw [show (D).step j ((D).rev b.val) = b.val from hs,(D).flip,b.property]
        decide
      rw [ite_eq_left rfl]
      exact side_tag W H keep j p u true x hc
  exact congrArg₂ (· * ·) hp hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
