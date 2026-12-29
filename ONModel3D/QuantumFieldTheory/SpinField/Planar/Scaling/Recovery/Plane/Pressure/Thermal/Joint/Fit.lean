module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Front
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Assemble.Definition
import Mathlib.Tactic.FinCases

/-! A bond leaving one positive sheet enters the reflected end of the
paired port. Every other bond stays on the same positive sheet. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance.Heat.Board.Pillow (surface)
open Balance.Heat.Board.Pillow.Port (cut_iff)
open Pillow (Tile target shape gluing)

variable {N : ℕ+} (W H : ZMod N.val → ℕ+)
variable {A B : Finset (Tile N)} (h : ∀ p, p ∈ B ↔ p ∉ A)

theorem whole_tile (j : Fin 2) (i : Tile N) :
    (whole W H).across j i = target j true false i := by
  change tileStep j i = _
  fin_cases j <;> exact Prod.ext (by simp [tileStep,target]) (by simp [tileStep,target])

theorem front_same (j : Fin 2) (x : (surface W H A).Site)
    (hn : ¬ (surface W H A).side ((surface W H A).step j x.val) ≠
      (surface W H A).side x.val) :
    (whole W H).step j (front W H x) =
      front W H ((surface W H A).origin ((surface W H A).step j x.val)) := by
  have hs := (not_not.mp hn).trans x.property
  have hi := (surface W H A).origin_left hs
  let s := gluing W H A
  by_cases hlt : x.val.coord j + 1 < (shape W H A x.val.tile j).val
  · have hw := (whole W H).step_inner (x := front W H x) (j := j) hlt
    obtain ⟨ht,hc⟩ := s.step_inner hlt
    refine Cell.ext (hw.1.trans ?_) fun k => ?_
    · change _ = ((surface W H A).origin _).val.tile.1.val
      rw [hi]
      exact congrArg (fun z => z.1.val) ht.symm
    rw [hw.2]
    change _ = ((surface W H A).origin _).val.coord k
    rw [hi]
    exact congrFun hc.symm k
  have hge := le_of_not_gt hlt
  have he : x.val.coord j + 1 = (shape W H A x.val.tile j).val := by
    have := (x.val.valid j).2
    omega
  have ht : target j true x.val.tile.2 x.val.tile.1.val ∈ A := by
    by_contra h
    exact hn ((cut_iff W H A j x.val).mpr ⟨he,h⟩)
  have hx : x.val.tile.2 = false := x.property
  have hs' : (surface W H A).step j x.val = s.cross j x.val := s.step_outer hge
  rw [(whole W H).step_outer (x := front W H x) (j := j) hge]
  refine Cell.ext ?_ fun k => ?_
  · change (whole W H).across j x.val.tile.1.val =
      ((surface W H A).origin _).val.tile.1.val
    rw [hi,hs',whole_tile]
    change target j true false x.val.tile.1.val = (Pillow.advance A j true x.val.tile).1.val
    rw [Pillow.advance,dite_eq_left ht]
    exact congrArg (fun t => target j true t x.val.tile.1.val) hx.symm
  change _ = ((surface W H A).origin _).val.coord k
  rw [hi,hs']
  have hr : s.reflect j x.val.tile = false := ite_eq_left ht
  simp only [Gluing.cross,hr]
  rfl

theorem front_across (j : Fin 2) (x : (surface W H A).Site)
    (hc : (surface W H A).side ((surface W H A).step j x.val) ≠
      (surface W H A).side x.val) :
    (whole W H).step j (front W H x) =
      front W H ((surface W H B).bind j (facing W H h j ⟨x.val,hc⟩)) := by
  let z : (surface W H A).Cut j := ⟨x.val,hc⟩
  let y := facing W H h j z
  have hx : z.val.tile.2 = false := x.property
  have hy : (surface W H B).side y.val = true := by
    change (!z.val.tile.2) = true
    rw [hx]
    rfl
  have hi : ((surface W H B).bind j y).val = (surface W H B).rev y.val :=
    (surface W H B).origin_right hy
  have he := ((cut_iff W H A j x.val).mp hc).1
  rw [(whole W H).step_outer (x := front W H x) (j := j) he.ge]
  refine Cell.ext ?_ fun k => ?_
  · change (whole W H).across j z.val.tile.1.val = ((surface W H B).bind j y).val.tile.1.val
    rw [whole_tile,hi]
    exact congrArg (fun t => target j true t z.val.tile.1.val) hx.symm
  change (if k = j then (0 : ℤ) else z.val.coord k) = ((surface W H B).bind j y).val.coord k
  rw [hi]
  change _ = flip true (shape W H B y.val.tile k).val (y.val.coord k)
  by_cases hk : k = j
  · subst k
    have hyj := ((cut_iff W H B j y.val).mp y.property).1
    simp only [ite_true,flip]
    omega
  rw [ite_eq_right hk,show y.val.coord k = _ from facing_coord W H h j z hk,
    show y.val.tile = _ from facing_tile W H h j z,facing_width W H h j z hk]
  exact (flip_involutive true _ _).symm

theorem compatible :
    Compatible (surface W H A) (surface W H B) (whole W H).step
      (atlas W H h) (pairing W H h) where
  side _ _ := rfl
  left j x := by
    split_ifs with h'
    · exact front_across W H h j x h'
    exact front_same W H j x h'
  right j x := by
    split_ifs with h'
    · exact front_across W H (complementary h) j x h'
    exact front_same W H j x h'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
