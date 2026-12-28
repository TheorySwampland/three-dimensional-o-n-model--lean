module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Cover.Cube

/-! Clipping any subfamily to the doubled test cube leaves a bounded number
of integer rectangles. Empty intersections may be discarded. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover

open StatisticalMechanics
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)
open Stress.Fixed.Construction.Displacement.Report.Layer.Ramp (mem_rect)

variable {a c x : Site} {r s : ℕ} {T U : Finset Site}

def clip (c : Site) (s r : ℕ) (a : Site) : Site × Site :=
  (fun i => max (a i - r) (c i - s),fun i => min (a i + r) (c i + s))

theorem clip_rect (c : Site) (s r : ℕ) (a : Site) :
    rect (clip c s r a) = move a (box r) ∩ move c (box s) := by
  ext x
  rw [mem_rect,Finset.mem_inter,mem_cube,mem_cube]
  simp only [clip,max_le_iff,le_min_iff]
  constructor
  · intro h
    exact ⟨fun i => ⟨(h i).1.1,(h i).2.1⟩,fun i => ⟨(h i).1.2,(h i).2.2⟩⟩
  rintro ⟨ha,hc⟩ i
  exact ⟨⟨(ha i).1,(hc i).1⟩,⟨(ha i).2,(hc i).2⟩⟩

theorem exchange (ha : x ∈ move a (box r)) (hc : x ∈ move c (box s)) :
    ¬ Disjoint (move c (box r)) (move a (box s)) := by
  refine Finset.not_disjoint_iff.mpr ⟨c+a-x,mem_cube.mpr fun i => ?_,mem_cube.mpr fun i => ?_⟩
  · have := mem_cube.mp ha i
    simp only [Pi.add_apply,Pi.sub_apply]
    omega
  have := mem_cube.mp hc i
  simp only [Pi.add_apply,Pi.sub_apply]
  omega

theorem clipped (h : bounded T r) (hu : U ⊆ T) (c : Site) :
    ∃ K : Finset (Site × Site), K.card ≤ 343 ∧
      ((U.biUnion fun a => move a (box r)) ∩ move c (box (2*r))) = K.biUnion rect := by
  let J := U.filter fun a => ¬ Disjoint (move c (box r)) (move a (box (2*r)))
  refine ⟨J.image (clip c (2*r) r),Finset.card_image_le.trans ?_,?_⟩
  · exact (Finset.card_le_card (Finset.filter_subset_filter _ hu)).trans (h c)
  rw [Finset.image_biUnion]
  ext x
  rw [Finset.mem_inter,Finset.mem_biUnion,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨a,ha,hx⟩,hc⟩
    refine ⟨a,Finset.mem_filter.mpr ⟨ha,exchange hx hc⟩,?_⟩
    rw [clip_rect]
    exact Finset.mem_inter.mpr ⟨hx,hc⟩
  rintro ⟨a,ha,hx⟩
  rw [clip_rect,Finset.mem_inter] at hx
  exact ⟨⟨a,(Finset.mem_filter.mp ha).1,hx.1⟩,hx.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Cover
end
