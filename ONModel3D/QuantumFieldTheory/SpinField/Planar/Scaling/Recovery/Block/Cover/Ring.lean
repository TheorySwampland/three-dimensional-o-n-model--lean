module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover

/-! Discard covering cubes that miss the separating surface. Every doubled
cube then stays between the two specified inner faces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {e : Site × Site} {r k n M L : ℕ} {T U : Finset Site}

theorem bounded.mono (h : bounded T r) (hu : U ⊆ T) : bounded U r :=
  fun c => (Finset.card_le_card (Finset.filter_subset_filter _ hu)).trans (h c)

theorem thin_inner (h : Size e n M) (hr : 1 ≤ r) (hk : 100*r ≤ k)
    (hn : k ≤ n) (hl : n ≤ L*r) :
    ∃ T : Finset Site, T.card ≤ count M L ∧
      (neighborhood (rect (erode e k)) \ rect (erode e k) ⊆
        T.biUnion fun c => move c (box r)) ∧
      (∀ c ∈ T, move c (box (2*r)) ⊆
        rect (erode e (k/2)) \ rect (erode e (2*k))) ∧ bounded T r := by
  obtain ⟨T,ht,hc,ha,hb⟩ := inner h hr hk hn hl
  let P := neighborhood (rect (erode e k)) \ rect (erode e k)
  let S := T.filter fun c => ¬ Disjoint (move c (box r)) P
  have hs : S ⊆ T := Finset.filter_subset _ _
  refine ⟨S,(Finset.card_le_card hs).trans ht,?_,?_,hb.mono hs⟩
  · intro x hx
    obtain ⟨c,hc',hy⟩ := Finset.mem_biUnion.mp (hc hx)
    exact Finset.mem_biUnion.mpr ⟨c,Finset.mem_filter.mpr
      ⟨hc',Finset.not_disjoint_iff.mpr ⟨x,hy,hx⟩⟩,hy⟩
  intro c hc' y hy
  obtain ⟨x,hx,hp⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hc').2
  refine Finset.mem_sdiff.mpr ⟨ha c (hs hc') hy,fun he =>
    (Finset.mem_sdiff.mp hp).2 (mem_rect.mpr fun j => ?_)⟩
  have h₁ := mem_cube.mp hx j
  have h₂ := mem_cube.mp hy j
  have h₃ := mem_rect.mp he j
  simp only [erode] at h₃ ⊢
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover
end
