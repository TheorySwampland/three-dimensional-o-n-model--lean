module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum.Atom

/-! An admissible label set splits across any separation respecting the original conflicts and scalar contacts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum

open Reference Finset Logarithm
open Real (exp)
open Reference.Gas (difference)
open scoped Classical Topology

variable {I : Type*} {G : Gas I} {H : Gas (Atom I)} {s : Finset I}
    {v u : Finset (Atom I)}

structure Tracks (G : Gas I) (H : Gas (Atom I)) : Prop where
  pair : ∀ {i j}, G.clash i j → H.clash (.inl i) (.inl j)
  mark : ∀ {i j t}, i ∈ t → G.clash i j → H.clash (.inr t) (.inl j)

theorem Tracks.left (h : Tracks G H) (hd : H.Apart u v) :
    G.Apart u.toLeft v.toLeft :=
  fun _ hi _ hj he => hd _ (mem_toLeft.mp hi) _ (mem_toLeft.mp hj) (h.pair he)

theorem Tracks.restrict (h : Tracks G H) (hd : H.Apart u v) (ha : admitted G s (u ∪ v)) :
    admitted G s u := by
  rw [admitted,toLeft_union,toRight_union] at ha
  obtain ⟨hs,hf⟩ := G.mem_families.mp ha.1
  refine ⟨G.mem_families.mpr ⟨subset_union_left.trans hs,hf.mono subset_union_left⟩,?_⟩
  intro t ht
  obtain ⟨hb,hc,i,hi,j,hj,he⟩ := G.mem_marked.mp (ha.2 (mem_union_left _ ht))
  have hl : j ∈ u.toLeft := (mem_union.mp hj).resolve_right
    (fun hj' => hd _ (mem_toRight.mp ht) _ (mem_toLeft.mp hj') (h.mark hi he))
  exact G.mem_marked.mpr ⟨hb,hc,i,hi,j,hl,he⟩

theorem Tracks.union (h : Tracks G H) (hd : H.Apart u v) :
    admitted G s (u ∪ v) ↔ admitted G s u ∧ admitted G s v := by
  constructor
  · intro ha
    refine ⟨h.restrict hd ha,h.restrict hd.flip ?_⟩
    rwa [union_comm]
  rintro ⟨hu,hv⟩
  obtain ⟨hs,hf⟩ := G.mem_families.mp hu.1
  obtain ⟨ht,hg⟩ := G.mem_families.mp hv.1
  rw [admitted,toLeft_union,toRight_union]
  refine ⟨G.mem_families.mpr ⟨union_subset hs ht,hf.union hg (h.left hd)⟩,?_⟩
  intro t ht
  rcases mem_union.mp ht with h₁|h₂
  · obtain ⟨ha,hb,i,hi,j,hj,he⟩ := G.mem_marked.mp (hu.2 h₁)
    exact G.mem_marked.mpr ⟨ha,hb,i,hi,j,mem_union_left _ hj,he⟩
  obtain ⟨ha,hb,i,hi,j,hj,he⟩ := G.mem_marked.mp (hv.2 h₂)
  exact G.mem_marked.mpr ⟨ha,hb,i,hi,j,mem_union_right _ hj,he⟩

variable {A : Type*} [CommRing A]

theorem part_empty (G : Gas I) (s : Finset I) (f : Atom I → A) : part G s f ∅ = 1 := by
  have hu : (∅ : Finset (Atom I)).toLeft = ∅ := by ext; simp
  have hv : (∅ : Finset (Atom I)).toRight = ∅ := by ext; simp
  have he : admitted G s ∅ := by
    rw [admitted,hu,hv]
    exact ⟨G.mem_families.mpr ⟨empty_subset _,fun _ hi => (notMem_empty _ hi).elim⟩,empty_subset _⟩
  rw [part,ite_eq_left he,prod_empty]

theorem Tracks.product (h : Tracks G H) (hd : H.Apart u v) (s : Finset I)
    (f : Atom I → A) : part G s f (u ∪ v) = part G s f u * part G s f v := by
  rw [part,h.union hd,prod_union hd.disjoint,part,part]
  split_ifs <;> simp_all

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Vacuum
end
