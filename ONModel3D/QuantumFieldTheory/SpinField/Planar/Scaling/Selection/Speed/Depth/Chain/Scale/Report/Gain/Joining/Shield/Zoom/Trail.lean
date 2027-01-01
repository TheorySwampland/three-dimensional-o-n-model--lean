module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.LocalStep
import Mathlib.Tactic.Linarith

/-! At base zero retain a path as well as the diameter. A diameter
alone does not control the number of large ancestor cubes visited
by an arbitrary sparse collection of points. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open Shield.Lattice (Mesh Space)
open Frontier (Layout Batch Children)
open scoped Classical

variable {T : Type} {R v r : ℝ} {k b : ℕ}
    {M : Mesh T R k} {D : Layout T}
    {I S : Finset T} {e : T}

def Trail (M : Mesh T R k) (r : ℝ) (I : Finset T) :=
  ∃ h : ℕ, h+1 ≤ I.card ∧ ∃ f : ℕ → Space,
    (∀ j < h, dist (f j) (f (j+1)) ≤ 14*r) ∧
    ∀ i ∈ I, ∃ j ≤ h, dist (f j) (M.center i) + M.width i ≤ 6*r

def onPath (M : Mesh T R k) (D : Layout T) (r : ℝ) : Layout T where
  level := D.level
  pivot := D.pivot
  last := D.last
  apart := D.apart
  no_self := D.no_self
  symmetric := D.symmetric
  nodes b I := D.nodes b I + if b = 0 → Trail M r I then 0 else 2*D.width*I.card+1
  depth _ hi := (D.depth _ hi).trans (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  width := D.width

theorem nodes (h : b = 0 → Trail M r I) : (onPath M D r).nodes b I = D.nodes b I := by
  simp only [onPath,ite_eq_left h,Nat.add_zero]

theorem trail_batch (h : Batch (onPath M D r) b I) :
    Batch D b I ∧ (b = 0 → Trail M r I) := by
  have hs := h.count
  simp only [onPath] at hs
  by_cases ha : b = 0 → Trail M r I
  · rw [ite_eq_left ha,Nat.add_zero] at hs
    exact ⟨⟨h.above,h.later,h.split,hs⟩,ha⟩
  rw [ite_eq_right ha] at hs
  omega

theorem batch (h : Batch D b I) (ha : b = 0 → Trail M r I) :
    Batch (onPath M D r) b I :=
  ⟨h.above,h.later,h.split,(nodes ha).trans_le h.count⟩

theorem Trail.replace (h : Trail M r I) (hm : I.card ≤ S.card)
    (hs : ∀ i ∈ S, ∃ j ∈ I, dist (M.center i) (M.center j) + M.width i ≤ M.width j) :
    Trail M r S := by
  obtain ⟨h,hh,f,hf,hw⟩ := h
  refine ⟨h,by omega,f,hf,?_⟩
  intro i hi
  obtain ⟨j,hj,hc⟩ := hs i hi
  obtain ⟨l,hl,hd⟩ := hw j hj
  rw [dist_comm] at hc
  exact ⟨l,hl,by linarith only [hd,hc,dist_triangle (f l) (M.center j) (M.center i)]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
