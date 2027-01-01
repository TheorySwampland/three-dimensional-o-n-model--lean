module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Trail
import Mathlib.Tactic.Linarith

/-! Each replacement preserves the original coarse path. Only base
zero needs the extra path condition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom

open Finset
open Shield.Lattice (Mesh Space)
open Frontier (Layout Batch Children)
open scoped Classical

variable {T : Type} {R v r : ℝ} {k b : ℕ}
    {M : Mesh T R k} {L : Layout T}
    {I S : Finset T} {e : T}

theorem trail_children (he : 0 < L.level e)
    (hi : ∀ i ∈ S, dist (M.center e) (M.center i) + 2*M.width i ≤ M.width e)
    (h : Children L e S) :
    Children (onPath M L r) e S where
  many := h.many
  later := h.later
  split := h.split
  keep := h.keep
  base := by
    have hh : L.level e = 0 → Trail M r S := fun h => (he.ne' h).elim
    exact (nodes hh).trans_le h.base
  extra := by
    intro b I hb hn
    obtain ⟨hl,hd⟩ := trail_batch hb
    have hcard : (insert e I).card ≤ (S ∪ I).card := by
      rw [card_union_of_disjoint (hl.replace hn h).1,card_insert_of_notMem hn]
      have := h.many
      omega
    have hu : b = 0 → Trail M r (S ∪ I) := by
      intro he
      refine (hd he).replace hcard ?_
      intro i hj
      rcases mem_union.mp hj with hs|hs
      · refine ⟨e,mem_insert_self _ _,?_⟩
        rw [dist_comm]
        linarith only [hi i hs,M.width_pos i]
      exact ⟨i,mem_insert_of_mem hs,by rw [dist_self,zero_add]⟩
    rw [nodes hu,nodes hd]
    exact h.extra hl hn

open MeasureTheory
open Frontier (Step Good Survey)

variable {Ω : Type} [MeasurableSpace Ω] {X : Survey T Ω} {μ ν : Measure Ω}
    {q B ε : ℝ}

theorem trail_step (he : 0 < L.level e)
    (hi : ∀ S ∈ X.choices e, ∀ i ∈ S, dist (M.center e) (M.center i) + 2*M.width i ≤ M.width e)
    (h : Step X L μ ν ε q B e) :
    Step X (onPath M L r) μ ν ε q B e where
  budget := h.budget
  children S hs := trail_children he (hi S hs) (h.children S hs)
  first := ⟨h.first.upper,h.first.record,h.first.bounded,h.first.small⟩
  record := h.record
  bounded := h.bounded
  mean := h.mean
  renew := by
    intro I O he hd ha g hg
    exact h.renew he hd ha g fun i h' =>
      ⟨(hg i h').upper,(hg i h').record,(hg i h').bounded,(hg i h').small⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom
end
