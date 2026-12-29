module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Defect.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Facing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Relabel
import Mathlib.Tactic.FinCases

/-! The two descriptions of each open face agree under the geometric
pairing of the hole and its exterior. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Cell

open Pressure.Thermal (Cell flip flip_involutive)
open Pressure.Thermal.Pillow (Tile shape target)
open Pressure.Thermal.Joint (pairing facing facing_coord rowEquiv)
open Balance.Heat.Board.Pillow (Active)
open Balance.Heat.Board.Pillow.Port (cut_iff)
open Scaling.Equator.Loop.Time.Light.Slab

variable (d a u c : ℕ+)

theorem face_pairing (s : Bool) (i : Fin d.val) :
    let E := pairing (split d a) (split u c) (A := tiles false) (B := tiles true)
      (fun _ => Finset.mem_compl) 1
    E (ports d a u c false (s,i)) = ports d a u c true (s,i) := by
  let W := split d a
  let H := split u c
  let x := ports d a u c false (s,i)
  let y := ports d a u c true (s,i)
  let h : ∀ p : Tile size, p ∈ tiles true ↔ p ∉ tiles false := fun _ => Finset.mem_compl
  let z := facing W H h 1 x
  change z = y
  have hi : (x.val.tile.1.val,x.val.tile.2) = ((0,0),!s) := ports_tile d a u c false s i
  have ho : (y.val.tile.1.val,y.val.tile.2) = ((0,1),s) := ports_tile d a u c true s i
  have hx : x.val.tile.1.val = (0,0) := congrArg Prod.fst hi
  have hs : x.val.tile.2 = !s := congrArg Prod.snd hi
  have ht : z.val.tile = y.val.tile := by
    apply Prod.ext
    · apply Subtype.ext
      change target 1 true x.val.tile.2 x.val.tile.1.val = y.val.tile.1.val
      have htarget : target 1 true (!s) ((0,0) : Tile size) = (0,1) := by
        cases s <;> decide
      rw [hs,hx,htarget]
      exact (congrArg Prod.fst ho).symm
    · change (!x.val.tile.2) = y.val.tile.2
      rw [hs,Bool.not_not]
      exact (congrArg Prod.snd ho).symm
  refine Subtype.ext (Cell.ext ht fun k => ?_)
  fin_cases k
  · have hd : shape W H (tiles false) x.val.tile 0 = d := by
      change split d a x.val.tile.1.val.1 = d
      rw [hx]
      exact ite_eq_left rfl
    change z.val.coord 0 = y.val.coord 0
    rw [show z.val.coord 0 = _ from facing_coord W H h 1 x (by decide),hd]
    change flip true d.val ((ports d a u c false (s,i)).val.coord 0) =
      (ports d a u c true (s,i)).val.coord 0
    rw [ports_x,ports_x]
    have hr : flip true d.val (i.val : ℤ) = (i.rev.val : ℤ) := by
      change (d.val : ℤ) - 1 - i.val = (i.rev.val : ℤ)
      rw [Fin.val_rev]
      have := i.isLt
      omega
    cases s
    · change flip true d.val (i.rev.val : ℤ) = (i.val : ℤ)
      rw [← hr,flip_involutive]
    · exact hr
  · have hz := ((cut_iff W H (tiles true) 1 z.val).mp z.property).1
    have hy := ((cut_iff W H (tiles true) 1 y.val).mp y.property).1
    rw [ht] at hz
    exact add_right_cancel (hz.trans hy.symm)

theorem faces_pair (L n : ℕ) (x : Active d L n × Active d L n) (k : Fin L)
    (i : (board d a u c false).Cut 1) :
    let E := pairing (split d a) (split u c) (A := tiles false) (B := tiles true)
      (fun _ => Finset.mem_compl) 1
    faces d a u c true L n x k (E i) = faces d a u c false L n x k i := by
  obtain ⟨⟨s,j⟩,rfl⟩ := (ports d a u c false).surjective i
  dsimp only
  rw [face_pairing,faces_apply,faces_apply]

theorem faces_word (L n : ℕ) :
    let E := pairing (split d a) (split u c) (A := tiles false) (B := tiles true)
      (fun _ => Finset.mem_compl) 1
    let u' := E.arrowCongr (Equiv.refl (Angular.Bits n))
    let l := faces d a u c false L n
    let r := faces d a u c true L n
    (l.prodCongr l).trans (rowEquiv L u') = r.prodCongr r := by
  let E := pairing (split d a) (split u c) (A := tiles false) (B := tiles true)
    (fun _ => Finset.mem_compl) 1
  let u' := E.arrowCongr (Equiv.refl (Angular.Bits n))
  let l := faces d a u c false L n
  let r := faces d a u c true L n
  have h (x : Active d L n × Active d L n) : (fun k => u' (l x k)) = r x := by
    funext k y
    obtain ⟨i,rfl⟩ := E.surjective y
    change l x k (E.symm (E i)) = r x k (E i)
    rw [E.symm_apply_apply]
    exact (faces_pair d a u c L n x k i).symm
  exact Equiv.ext fun x => Prod.ext (h x.1) (h x.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Defect.Cell
end
