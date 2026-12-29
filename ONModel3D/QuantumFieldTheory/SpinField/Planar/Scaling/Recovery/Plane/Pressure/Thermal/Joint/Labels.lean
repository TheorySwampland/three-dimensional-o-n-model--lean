module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Facing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Joint.Relabel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Labels
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Balance.Heat.Board.Pillow.Port
import Mathlib.Tactic.FinCases

/-! The common physical label identifies facing ports of the four holes
and their complement at every time coordinate. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint

open Balance
open Balance.Heat.Board.Pillow
open Scaling.Equator.Loop.Time.Light.Slab
open Pressure.Thermal.Pillow (alternate four fourSize shape target Tile)

private theorem flip_transverse (d : ℕ+) (t side : Bool) (i : Fin d.val) :
    flip true d.val (Port.transverse t side i).val = (Port.transverse t (!side) i).val := by
  let z := Port.transverse t false i
  have hz : flip true d.val z.val = (z.rev.val : ℤ) := by
    change (d.val : ℤ) - 1 - z.val = (z.rev.val : ℤ)
    rw [Fin.val_rev]
    have := z.isLt
    omega
  cases side
  · exact hz
  · change flip true d.val (z.rev.val : ℤ) = (z.val : ℤ)
    rw [← hz, flip_involutive]

theorem four_pairing (d a b c : ℕ+) (s r t : Bool) (i : Fin d.val) :
    let E := pairing (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
      (fun _ => Finset.mem_compl) 1
    E (Port.inside d a b c (s,r,t,i)) = Port.outside d a b c (s,r,t,i) := by
  let W := alternate d a
  let H := alternate b c
  let x := Port.inside d a b c (s,r,t,i)
  let y := Port.outside d a b c (s,r,t,i)
  let h : ∀ p : Tile fourSize, p ∈ fourᶜ ↔ p ∉ four := fun _ => Finset.mem_compl
  let z := facing W H h 1 x
  change z = y
  have hi : (x.val.tile.1.val, x.val.tile.2) = (Port.hole r t, Bool.xor s r) :=
    Port.inside_tile d a b c s r t i
  have ho :
      (y.val.tile.1.val, y.val.tile.2) =
        (target 1 true (Bool.xor s r) (Port.hole r t), !(Bool.xor s r)) :=
    Port.outside_tile d a b c s r t i
  have hx := congrArg Prod.fst hi
  have hs := congrArg Prod.snd hi
  have ht : z.val.tile = y.val.tile := by
    apply Prod.ext
    · apply Subtype.ext
      change target 1 true x.val.tile.2 x.val.tile.1.val = y.val.tile.1.val
      exact (congrArg₂ (target 1 true) hs hx).trans (congrArg Prod.fst ho).symm
    · change (!x.val.tile.2) = y.val.tile.2
      exact (congrArg Bool.not hs).trans (congrArg Prod.snd ho).symm
  refine Subtype.ext (Cell.ext ht fun k => ?_)
  fin_cases k
  · have hd : shape W H four x.val.tile 0 = d := by
      change alternate d a x.val.tile.1.val.1 = d
      change x.val.tile.1.val = Port.hole r t at hx
      rw [hx]
      cases t <;> simp [Port.hole]
    change z.val.coord 0 = y.val.coord 0
    rw [show z.val.coord 0 = _ from facing_coord W H h 1 x (by decide), hd]
    change flip true d.val ((Port.inside d a b c (s,r,t,i)).val.coord 0) =
      (Port.outside d a b c (s,r,t,i)).val.coord 0
    rw [Port.inside_transverse, Port.outside_transverse]
    exact flip_transverse d t (Bool.xor s r) i
  · have hz := ((Port.cut_iff W H fourᶜ 1 z.val).mp z.property).1
    have hy := ((Port.cut_iff W H fourᶜ 1 y.val).mp y.property).1
    rw [ht] at hz
    exact add_right_cancel (hz.trans hy.symm)

theorem four_label_apply (d a b c : ℕ+) (L n : ℕ)
    (x : Optimize.F (Active d L n)) (k : Fin L)
    (i : (surface (alternate d a) (alternate b c) four).Cut 1) :
    let E := pairing (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
      (fun _ => Finset.mem_compl) 1
    outerLabels d a b c L n x k (E i) = innerLabels d a b c L n x k i := by
  obtain ⟨⟨s,r,t,j⟩, rfl⟩ := (Port.inside d a b c).surjective i
  dsimp only
  rw [four_pairing]
  unfold outerLabels innerLabels
  rw [labels_apply, labels_apply]

theorem four_labels (d a b c : ℕ+) (L n : ℕ) :
    let E := pairing (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
      (fun _ => Finset.mem_compl) 1
    let u := E.arrowCongr (Equiv.refl (Angular.Bits n))
    let l := innerLabels d a b c L n
    let r := outerLabels d a b c L n
    (l.prodCongr l).trans (rowEquiv L u) = r.prodCongr r := by
  let E := pairing (alternate d a) (alternate b c) (A := four) (B := fourᶜ)
    (fun _ => Finset.mem_compl) 1
  let u := E.arrowCongr (Equiv.refl (Angular.Bits n))
  let l := innerLabels d a b c L n
  let r := outerLabels d a b c L n
  have h (x : Optimize.F (Active d L n)) : (fun k => u (l x k)) = r x := by
    funext k y
    obtain ⟨i,rfl⟩ := E.surjective y
    change l x k (E.symm (E i)) = r x k (E i)
    rw [E.symm_apply_apply]
    exact (four_label_apply d a b c L n x k i).symm
  exact Equiv.ext fun x => Prod.ext (h x.1) (h x.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal.Joint
end
