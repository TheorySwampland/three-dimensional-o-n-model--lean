module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cell.Resolve

/-! The actual indices on the finite partition preserve the Boolean
operations needed for all conditional and ordinary measurements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell

open Set Metric
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : Set ℂ → VonNeumannAlgebra H} {A B E F : Set ℂ} {z : ℂ} {r : ℝ}
    {ι : Type*}

variable [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ} {T : Finset ι}

theorem index_union (A : Set ℂ) (D : ι → Set ℂ) (E F : Set ℂ) :
    index A D (E ∪ F) = index A D E ∪ index A D F := by
  ext T
  simp only [Finset.mem_union,mem_index,inter_union_distrib_left,union_nonempty]

theorem index_empty : index A D ∅ = ∅ := by
  ext T
  simp [mem_index]

theorem index_disjoint (e : Resolves A D F) (h : Disjoint E F) :
    Disjoint (index A D E) (index A D F) := by
  refine Finset.disjoint_left.mpr ?_
  intro T ht hu
  obtain ⟨_,hz,hi⟩ := mem_index.mp ht
  exact disjoint_left.mp h hi (e.piece hu hz)

theorem index_mono (h : E ⊆ F) : index A D E ⊆ index A D F := by
  intro _ he
  exact mem_index.mpr ((mem_index.mp he).mono (inter_subset_inter_right _ h))

theorem index_inter (e : Resolves A D F) (E : Set ℂ) :
    index A D (E ∩ F) = index A D E ∩ index A D F := by
  ext T
  rw [Finset.mem_inter]
  refine ⟨fun h => ⟨index_mono inter_subset_left h,index_mono inter_subset_right h⟩,?_⟩
  rintro ⟨he,hf⟩
  obtain ⟨_,hz,hi⟩ := mem_index.mp he
  exact mem_index.mpr ⟨_,hz,hi,e.piece hf hz⟩

theorem index_sdiff (e : Resolves A D F) (E : Set ℂ) :
    index A D (E \ closure F) = index A D E \ index A D F := by
  ext T
  rw [Finset.mem_sdiff]
  refine ⟨fun h => ⟨index_mono sdiff_subset h,fun he => ?_⟩,?_⟩
  · obtain ⟨_,hz,_,hf⟩ := mem_index.mp h
    exact hf (subset_closure (e.piece he hz))
  rintro ⟨he,hf⟩
  obtain ⟨_,hz,hi⟩ := mem_index.mp he
  exact mem_index.mpr ⟨_,hz,hi,e.miss hf hz⟩

theorem Chart.full (c : Chart M A D) : algebra M A D Finset.univ = M A :=
  (recover c.opened c.seams c.open_base c.bounded Subset.rfl
    (fun _ ha _ => iff_of_true ha (Finset.mem_univ _))).symm

theorem index_outside (d : Resolves A D E) (e : Resolves A D F)
    (ht : T ∈ index A D E \ index A D F) : tile A D T ⊆ E \ closure F := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_sdiff.mp ht
  exact fun _ hz => ⟨d.piece h₁ hz,e.miss h₂ hz⟩

theorem apart_index (d : Resolves A D E) (e : Resolves A D F)
    (hd : Disjoint E F) (hg : ∀ z ∈ E, ∀ w ∈ F, r < dist z w) :
    ∀ S ∈ index A D E, ∀ T ∈ index A D F, apart (tile A D) r S T := by
  intro S hs T ht
  exact ⟨fun h => Finset.disjoint_left.mp (index_disjoint e hd) hs (h.symm ▸ ht),
    fun _ hz _ hw => hg _ (d.piece hs hz) _ (e.piece ht hw)⟩

theorem apart_outer (d : Resolves A D E) (e : Resolves A D F)
    (hd : E ⊆ F) (hg : ∀ z ∈ E, ∀ w ∈ (closure F)ᶜ, r < dist z w) :
    ∀ S ∈ index A D E, ∀ T ∈ (index A D F)ᶜ, apart (tile A D) r S T := by
  intro S hs T ht
  have hh := Finset.mem_compl.mp ht
  exact ⟨fun h => hh (h ▸ index_mono hd hs),fun _ hz _ hw => hg _ (d.piece hs hz) _ (e.miss hh hw)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cell
