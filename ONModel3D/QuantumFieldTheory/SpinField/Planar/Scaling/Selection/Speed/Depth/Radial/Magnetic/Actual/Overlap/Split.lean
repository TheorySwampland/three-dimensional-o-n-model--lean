module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Exterior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Fibre.Ring
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Split
import Mathlib.Tactic.Positivity

/-! The same exterior function is permitted on one side of every
annulus comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Finset UniqueCFT.Report
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Recovery.Letter (Word)
open Critical.Cut (box_subset)
open Chain.Scale.Report.Gain (ReadsOn)
open Chain.Scale.Report.Gain.Carrier.Balance
open Actual.Update
open Actual.Update.Ring
open scoped Classical

variable {A U Z : Type} [Fintype A] [Fintype U] {m N r d k : ℕ} {P : Precision}
    {b : Word A m × U → Z} {p : Law (Word (Word A m × U) N)}
    {g : Word (Word A m × U) N → ℝ}

theorem split_wall (H : Layers A) (hr : 16 ≤ r) (hs : cover d r ≤ N)
    (hN : Within P (combine N m)) (hp : Shields P b p d k r)
    {J : Word A (combine N m) → ℝ} (hJ : Outside (combine (7*radius r d) m) J)
    (hB : ∀ x, |J x| ≤ 2*P.H^4)
    (hg : ReadsOn (fun i : ↥(box N) => i.val ∈ box r) g)
    (R : Finset (Fin (d+1))) (hR : R.Nonempty) :
    Fibre.Split P b id p p d k g (panel P H r R + J ∘ Fibre.fine) (panel P H r R) := by
  obtain ⟨i,hi⟩ := hR
  let a := radius r i.val
  obtain ⟨har,_,hl,ht⟩ := guard hr (Nat.le_of_lt_succ i.isLt) hs
  have ha : 0 < a := by unfold a; omega
  have hb : r ≤ combine N m := (show r ≤ N by omega).trans (le_combine _ _)
  have he := hp i (box_subset hl)
  have hd : Shield p b (2*a) (box_subset hl) (P.E^k) := by
    intro F hF he
    obtain ⟨G,hG⟩ := hp i (box_subset hl) F hF he
    exact ⟨G,fun H hH hH' => (hG H hH hH').trans (pow_le_pow_of_le_one
      P.positive.le P.small (Nat.le_mul_of_pos_left _ (by positivity)))⟩
  have hgr : ReadsOn (fun j : ↥(box N) => j.val ∈ box (2*a)) g :=
    fun x y e => hg x y fun j hj => e j (box_subset (by unfold a; omega) hj)
  refine ⟨2*a,7*a,_,_,inner P H R r a,outer P H R r a + J ∘ Fibre.fine,
    outer P H R r a,he,hd,inner_sees b le_rfl hl,?_,Ring.split P H R ha ht,
    ?_,?_,?_,inside_read P H R har,inside_read P H R har,hgr,hgr,?_,outside_read P H R b hi har⟩
  · rw [Ring.split P H R ha ht,add_assoc]
    rfl
  · intro x
    exact (bounded hN hb H R (box_subset (Update.Ring.inside m ha ht)) x).trans (P.pow_mono (by decide))
  · intro x
    exact P.abs_add ((bounded hN hb H R sdiff_subset x).trans (P.pow_mono (by decide : 4 ≤ 5)))
      ((hB _).trans (P.increase (by norm_num) 4))
  · intro x
    exact (bounded hN hb H R sdiff_subset x).trans (P.pow_mono (by decide))
  intro x y ht' he'
  refine congrArg₂ (· + ·) (outside_read P H R b hi har x y ht' he') (hJ _ _ ?_)
  have hi' : 7*a ≤ 7*radius r d :=
    Nat.mul_le_mul_left _ (radius_mono _ (Nat.le_of_lt_succ i.isLt))
  exact ungroup_agrees (fun j hj => congrArg Prod.fst
    (he' j fun h => hj (box_subset ((Nat.sub_le _ _).trans hi') h)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
