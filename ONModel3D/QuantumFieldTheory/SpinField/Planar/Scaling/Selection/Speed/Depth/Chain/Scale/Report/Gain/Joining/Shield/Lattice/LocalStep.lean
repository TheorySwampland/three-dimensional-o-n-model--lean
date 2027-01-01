module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice.LocalList
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Replacement
import Mathlib.Tactic.Linarith

/-! Children of one query fit in its physical box. Replacing that query
cannot increase the diameter of the old list or shorten the list.
The survey and the reference laws are unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice

open Finset
open Frontier (Layout Batch Children)
open scoped Classical

variable {T : Type} {R v r : ℝ} {k b : ℕ}
    {M : Mesh T R k} {L : Layout T} {height : ℕ → ℝ}
    {I S : Finset T} {e : T}

theorem local_children (hr : 0 ≤ r) (he : 0 < L.level e)
    (hw : 2*M.width e ≤ height (L.level e))
    (hi : ∀ i ∈ S, dist (M.center e) (M.center i) + 2*M.width i ≤ M.width e)
    (h : Children L e S) :
    Children (localPlan M L height v r) e S where
  many := h.many
  later := h.later
  split := h.split
  keep := h.keep
  base := by
    have hh : LocalList M height v r (L.level e) S := by
      refine ⟨?_,fun h => (he.ne' h).elim⟩
      intro i hi' j hj'
      rw [ite_eq_right he.ne']
      have h₁ := hi i hi'
      rw [dist_comm] at h₁
      linarith only [h₁,hi j hj',M.width_pos i,M.width_pos j,hw,
        dist_triangle (M.center i) (M.center e) (M.center j)]
    exact (local_nodes hh).trans_le h.base
  extra := by
    intro b I hb hn
    obtain ⟨hl,hd⟩ := local_batch hb
    have hcard : (insert e I).card ≤ (S ∪ I).card := by
      rw [card_union_of_disjoint (hl.replace hn h).1,card_insert_of_notMem hn]
      have := h.many
      omega
    have hu : LocalList M height v r b (S ∪ I) := by
      refine hd.replace hr hcard ?_
      intro i hj
      rcases mem_union.mp hj with hs|hs
      · refine ⟨e,mem_insert_self _ _,?_⟩
        rw [dist_comm]
        linarith only [hi i hs,M.width_pos i]
      exact ⟨i,mem_insert_of_mem hs,by rw [dist_self,zero_add]⟩
    rw [local_nodes hu,local_nodes hd]
    exact h.extra hl hn

open MeasureTheory
open Frontier (Step Good Survey)

variable {Ω : Type} [MeasurableSpace Ω] {X : Survey T Ω} {μ ν : Measure Ω}
    {q B ε : ℝ}

theorem local_step (hr : 0 ≤ r) (he : 0 < L.level e)
    (hw : 2*M.width e ≤ height (L.level e))
    (hi : ∀ S ∈ X.choices e, ∀ i ∈ S, dist (M.center e) (M.center i) + 2*M.width i ≤ M.width e)
    (h : Step X L μ ν ε q B e) :
    Step X (localPlan M L height v r) μ ν ε q B e where
  budget := h.budget
  children S hs := local_children hr he hw (hi S hs) (h.children S hs)
  first := ⟨h.first.upper,h.first.record,h.first.bounded,h.first.small⟩
  record := h.record
  bounded := h.bounded
  mean := h.mean
  renew := by
    intro I O he hd ha g hg
    exact h.renew he hd ha g fun i h' =>
      ⟨(hg i h').upper,(hg i h').record,(hg i h').bounded,(hg i h').small⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Lattice
end
