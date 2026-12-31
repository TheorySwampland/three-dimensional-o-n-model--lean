module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Piece
import Mathlib.Tactic.Push

/-! Every occupied set has a unique decomposition into a separated family of connected components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {s t : Finset I} {c d : Finset (Finset I)}

theorem decompose (G : Gas I) (s : Finset I) : ∃ c, Pack G s c ∧ cover c = s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · by_cases hc : G.Connected s
      · refine ⟨{s},(blocks G).mem_families.mpr ⟨singleton_subset_iff.mpr
          (mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hc⟩),?_⟩,by simp [cover]⟩
        intro u hu v hv _
        exact (mem_singleton.mp hu).trans (mem_singleton.mp hv).symm
      rw [Gas.Connected, and_iff_right hs] at hc
      push Not at hc
      obtain ⟨u,v,hu,hv,he,hd⟩ := hc
      have hl : u ⊂ s := by
        rw [he]
        refine ⟨subset_union_left,fun h => ?_⟩
        obtain ⟨x,hx⟩ := hv
        exact disjoint_left.mp hd.disjoint (h (mem_union_right _ hx)) hx
      have hr : v ⊂ s := by
        rw [he]
        refine ⟨subset_union_right,fun h => ?_⟩
        obtain ⟨x,hx⟩ := hu
        exact disjoint_left.mp hd.disjoint hx (h (mem_union_left _ hx))
      obtain ⟨c,hc,hc'⟩ := ih u hl
      obtain ⟨d,hd',hd''⟩ := ih v hr
      rw [he]
      refine ⟨_,hc.join hd' hd,?_⟩
      rw [cover,union_biUnion]
      exact congrArg₂ (· ∪ ·) hc' hd''
    have he := not_nonempty_iff_eq_empty.mp hs
    exact ⟨∅,(blocks G).mem_families.mpr ⟨empty_subset _,fun _ hu => (notMem_empty _ hu).elim⟩,
      by simp [cover,he]⟩

theorem Pack.contains (h : Pack G s c) (hc : G.Connected t) (hs : t ⊆ cover c) :
    ∃ u ∈ c, t ⊆ u := by
  obtain ⟨i,hi⟩ := hc.1
  obtain ⟨u,hu,hi'⟩ := mem_biUnion.mp (hs hi)
  refine ⟨u,hu,?_⟩
  by_contra ht
  obtain ⟨j,hj,hj'⟩ := not_subset.mp ht
  refine hc.2 (t ∩ u) (t \ u) ⟨i,mem_inter.mpr ⟨hi,hi'⟩⟩
    ⟨j,mem_sdiff.mpr ⟨hj,hj'⟩⟩ (by ext; simp) ?_
  intro x hx y hy
  obtain ⟨v,hv,hy'⟩ := mem_biUnion.mp (hs (mem_sdiff.mp hy).1)
  have hn : u ≠ v := fun he => (mem_sdiff.mp hy).2 (he.symm ▸ hy')
  exact h.apart hu hv hn x (mem_inter.mp hx).2 y hy'

theorem Pack.included (h : Pack G s c) (g : Pack G s d) (he : cover c = cover d) :
    c ⊆ d := by
  intro u hu
  obtain ⟨v,hv,ha⟩ := g.contains (h.piece hu).2
    (by rw [← he]; exact subset_biUnion_of_mem id hu)
  obtain ⟨w,hw,hb⟩ := h.contains (g.piece hv).2
    (by rw [he]; exact subset_biUnion_of_mem id hv)
  have ht : u = w := by
    by_contra hn
    obtain ⟨i,hi⟩ := (h.piece hu).2.1
    exact h.apart hu hw hn i hi i (hb (ha hi)) (G.self _)
  exact (Subset.antisymm ha (ht.symm ▸ hb)).symm ▸ hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
