module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Mirror.Basic
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Pillow.Basic

/-! The sheet reflection reverses each coordinate step of the glued pillow. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow

open Pressure.Thermal (Cell flip)
open Pressure.Thermal.Pillow (Tile shape gluing advance reflect target target_flip target_inverse)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+) (keep : Finset (Tile N))

local notation "D" => shape W H keep
local notation "X" => Cell D

theorem step_reflect (j : Fin 2) (x : X) :
    (gluing W H keep).step j (mirror W H keep ((gluing W H keep).step j x)) =
      mirror W H keep x := by
  let s := gluing W H keep
  change s.step j (mirror W H keep (s.step j x)) = _
  by_cases hj : x.coord j + 1 < (D x.tile j).val
  · let y := s.step j x
    let z := mirror W H keep y
    have hy : y.tile = x.tile := (s.step_inner hj).1
    have hc : y.coord = Function.update x.coord j (x.coord j + 1) := (s.step_inner hj).2
    have hwidth : D z.tile j = D x.tile j := by
      change D y.tile j = _
      rw [hy]
    have hzj : z.coord j = ((D x.tile j).val : ℤ) - 1 - (x.coord j + 1) := by
      change (mirror W H keep y).coord j = _
      rw [mirror_coord, hy, hc, Function.update_self]
    have hinner : z.coord j + 1 < (D z.tile j).val := by
      rw [hzj, hwidth]
      have hx := (x.valid j).1
      omega
    have hz := s.step_inner hinner
    change s.step j z = _
    refine Cell.ext (hz.1.trans ?_) fun k => ?_
    · change (y.tile.1, !y.tile.2) = (x.tile.1, !x.tile.2)
      rw [hy]
    rw [hz.2, mirror_coord W H keep x k]
    by_cases hk : k = j
    · subst k
      rw [Function.update_self, hzj]
      omega
    · rw [Function.update_of_ne hk]
      change (mirror W H keep y).coord k = _
      rw [mirror_coord, hy, hc, Function.update_of_ne hk]
  have hout : (D x.tile j).val ≤ x.coord j + 1 := le_of_not_gt hj
  by_cases hn : target j true x.tile.2 x.tile.1.val ∈ keep
  · let y := s.cross j x
    let z := mirror W H keep y
    have hy : y.tile = (⟨_, hn⟩, x.tile.2) := by
      change advance keep j true x.tile = _
      rw [advance, dite_eq_left hn]
    have hz : z.tile = (⟨_, hn⟩, !x.tile.2) := by
      change (mirror W H keep y).tile = _
      rw [mirror_tile, hy]
    have hback : target j true z.tile.2 z.tile.1.val = x.tile.1.val := by
      rw [hz]
      exact (target_flip j false x.tile.2 _).trans (target_inverse j true x.tile.2 x.tile.1.val)
    have hkeep : target j true z.tile.2 z.tile.1.val ∈ keep := hback ▸ x.tile.1.property
    have hyj : y.coord j = 0 := by
      change (if j = j then (0 : ℤ) else _) = _
      exact ite_eq_left rfl
    have hzout : (D z.tile j).val ≤ z.coord j + 1 := by
      change ((D y.tile j).val : ℤ) ≤ (mirror W H keep y).coord j + 1
      rw [mirror_coord, hyj]
      omega
    rw [s.step_outer hout]
    change s.step j z = _
    rw [s.step_outer hzout]
    refine Cell.ext ?_ fun k => ?_
    · change advance keep j true z.tile = (x.tile.1, !x.tile.2)
      rw [advance, dite_eq_left hkeep]
      have hside : z.tile.2 = !x.tile.2 := congrArg Prod.snd hz
      exact Prod.ext (Subtype.ext hback) hside
    by_cases hk : k = j
    · subst k
      rw [mirror_coord]
      change (if j = j then (0 : ℤ) else _) = _
      rw [ite_eq_left rfl]
      have hx := (x.valid j).2
      omega
    · have hyk : y.coord k = x.coord k := by
        change (if k = j then 0 else flip (reflect keep j x.tile) (D x.tile k).val (x.coord k)) = _
        simp only [ite_eq_right hk, reflect, ite_eq_left hn]
        rfl
      have hwidth := s.width j x.tile k hk
      change D y.tile k = D x.tile k at hwidth
      change (if k = j then 0 else flip (reflect keep j z.tile) (D z.tile k).val (z.coord k)) = _
      simp only [ite_eq_right hk, reflect, ite_eq_left hkeep]
      change (mirror W H keep y).coord k = (mirror W H keep x).coord k
      rw [mirror_coord, mirror_coord, hyk, hwidth]
  · have hswitch : (s.step j x).tile.2 ≠ x.tile.2 := by
      rw [s.step_outer hout]
      change (advance keep j true x.tile).2 ≠ x.tile.2
      rw [advance, dite_eq_right hn]
      change (!x.tile.2) ≠ x.tile.2
      cases x.tile.2 <;> decide
    have he := step_switch W H keep j x hswitch
    change s.step j x = mirror W H keep x at he
    rw [he, mirror_involutive W H keep, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Balance.Heat.Board.Pillow
end
