module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Restore
import Mathlib.Tactic.Tauto

/-! Splitting two precision panels without duplicating identical labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset UniqueCFT.Entropy
open NonGaussian (betaChi boxSum)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Entry old localH labels)
open Shell.Fisher (factor)
open Bridge (tags Limited)

variable {ν : Channel.State} {U Λ S T P L : Finset Site} {D K : Finset White.Tag}
    {A : Finset Magnetic.Tag} {F G B H : Finset Entry}
    {X M E C γ Z p e b : ℝ} {R : ℕ}

/-- The retained labels, keeping site and precision together. -/
def remain (Y₀ Y₁ : Panel) (T : Finset Site) :=
  (tags Y₀ ∪ tags Y₁).filter fun j => j.1 ∉ T

private def bring (Y : Panel) (T : Finset Site) (K : Finset White.Tag) : Panel :=
  ⟨Y.support.filter fun x => x ∈ T ∧ (x,Y.weight x) ∉ K, Y.weight⟩

private theorem bring_mem {j : White.Tag} {Y : Panel} :
    j ∈ tags (bring Y T K) ↔ j ∈ tags Y ∧ j.1 ∈ T ∧ j ∉ K := by
  constructor
  · intro h
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨hs,ht⟩ := mem_filter.mp hx
    exact ⟨mem_image_of_mem (fun x => (x,Y.weight x)) hs, ht⟩
  rintro ⟨hj,ht,hk⟩
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
  exact mem_image_of_mem (fun x => (x,Y.weight x)) (mem_filter.mpr ⟨hx,ht,hk⟩)

private theorem bring_disjoint (Y : Panel) (T : Finset Site) (K : Finset White.Tag) :
    Disjoint K (tags (bring Y T K)) :=
  disjoint_left.mpr fun _ hj hk => (bring_mem.mp hk).2.2 hj

private theorem bring_inside (Y : Panel) (T : Finset Site) (K : Finset White.Tag) :
    (bring Y T K).support ⊆ T := fun _ hx => (mem_filter.mp hx).2.1

/-- Rebuilding the whole panel list requires two rounds. Identical
labels on overlapping supports occur only in the first round. -/
theorem split (Y₀ Y₁ : Panel) (T : Finset Site) :
    ∃ V W : Panel, V.support ⊆ T ∧ W.support ⊆ T ∧
      Disjoint (remain Y₀ Y₁ T) (tags V) ∧
      Disjoint (remain Y₀ Y₁ T ∪ tags V) (tags W) ∧
      remain Y₀ Y₁ T ∪ tags V ∪ tags W = tags Y₀ ∪ tags Y₁ := by
  let K := remain Y₀ Y₁ T
  let V := bring Y₀ T K
  let W := bring Y₁ T (K ∪ tags V)
  refine ⟨V, W, bring_inside .., bring_inside .., bring_disjoint .., bring_disjoint .., ?_⟩
  ext j
  simp only [W,V,K,remain,mem_union,mem_filter,bring_mem]
  tauto

theorem Generated.add (h : Generated S D G) (Y : Panel) :
    Generated S (D ∪ tags Y) (G ∪ old Y.read) := by
  rw [← Bridge.tags_read]
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases mem_union.mp (mem_toLeft.mp (mem_toLeft.mp hx)) with h' | h'
    · exact h.1 (mem_toLeft.mpr (mem_toLeft.mpr h'))
    simp at h'
  · intro j hj
    rcases mem_union.mp (mem_toLeft.mp (mem_toRight.mp hj)) with h' | h'
    · exact mem_union_left _ (h.2.1 (mem_toRight.mpr (mem_toLeft.mpr h')))
    exact mem_union_right _ (by simpa using h')
  intro j hj
  rcases mem_union.mp (mem_toRight.mp hj) with h' | h'
  · exact h.2.2 j (mem_toRight.mpr h')
  simp [Magnetic.old] at h'

theorem labels_add (L : Finset Site) (D : Finset White.Tag) (A : Finset Magnetic.Tag)
    (Y : Panel) :
    labels (White.labels L D) A ∪ old Y.read = labels (White.labels L (D ∪ tags Y)) A := by
  simp only [labels,White.labels,image_union,Magnetic.old_union,Bridge.tags_read]
  ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
