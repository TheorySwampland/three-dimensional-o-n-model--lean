module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.Inner
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Batch
import Mathlib.Tactic.Linarith

/-! Track the physical diameter of every charged list. A batch at a
positive base must fit in that base scale. At base zero the initial
annulus is instead paid for by the length of the initial path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Frontier (Layout Batch Children)
open scoped Classical

variable {T : Type} {R v r : ℝ} {k b : ℕ}
    {M : Mesh T R k} {L : Layout T} {height : ℕ → ℝ}
    {I S : Finset T} {e : T}

structure LocalList (M : Mesh T R k) (height : ℕ → ℝ) (v r : ℝ)
    (b : ℕ) (I : Finset T) : Prop where
  close : ∀ i ∈ I, ∀ j ∈ I,
    dist (M.center i) (M.center j) + M.width i + M.width j ≤
      (if b = 0 then 3*v else height b)
  many : b = 0 → v ≤ 512*r*I.card

def localPlan (M : Mesh T R k) (L : Layout T) (height : ℕ → ℝ) (v r : ℝ) : Layout T where
  level := L.level
  pivot := L.pivot
  last := L.last
  apart := L.apart
  no_self := L.no_self
  symmetric := L.symmetric
  nodes b I := L.nodes b I + if LocalList M height v r b I then 0 else 2*L.width*I.card+1
  depth _ hi := (L.depth _ hi).trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  width := L.width

theorem local_nodes (h : LocalList M height v r b I) :
    (localPlan M L height v r).nodes b I = L.nodes b I := by
  simp only [localPlan,ite_eq_left h,Nat.add_zero]

theorem local_batch (h : Batch (localPlan M L height v r) b I) :
    Batch L b I ∧ LocalList M height v r b I := by
  have hs := h.count
  simp only [localPlan] at hs
  by_cases ha : LocalList M height v r b I
  · rw [ite_eq_left ha,Nat.add_zero] at hs
    exact ⟨⟨h.above,h.later,h.split,hs⟩,ha⟩
  rw [ite_eq_right ha] at hs
  omega

theorem LocalList.batch (h : LocalList M height v r b I) (hb : Batch L b I) :
    Batch (localPlan M L height v r) b I :=
  ⟨hb.above,hb.later,hb.split,(local_nodes h).trans_le hb.count⟩

theorem LocalList.replace (h : LocalList M height v r b I) (hr : 0 ≤ r)
    (hm : I.card ≤ S.card) (hs : ∀ i ∈ S, ∃ j ∈ I,
      dist (M.center i) (M.center j) + M.width i ≤ M.width j) :
    LocalList M height v r b S where
  close i hi j hj := by
    obtain ⟨a,ha,hu⟩ := hs i hi
    obtain ⟨c,hc,hv⟩ := hs j hj
    rw [dist_comm] at hv
    linarith only [h.close a ha c hc,hu,hv,dist_triangle (M.center i) (M.center a) (M.center j),
      dist_triangle (M.center a) (M.center c) (M.center j)]
  many he := (h.many he).trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hm) (mul_nonneg (by norm_num) hr))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
