module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Resume

/-! Two successive restorations in the same mixed information table. -/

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

variable {f : Finset Entry → ℝ}

theorem Comparison.pair (Y₀ Y₁ : Panel)
    (s : Comparison f (old (truth P)) (labels (White.labels L (remain Y₀ Y₁ T)) A)
      F B H p e)
    (hs : Submodular f) (hp : 0 ≤ p) (hu : p ≤ 1)
    (hg : Generated S (remain Y₀ Y₁ T)
      (old (truth P) ∪ (labels (White.labels L (remain Y₀ Y₁ T)) A ∪ F)))
    (cost : ∀ (K : Finset White.Tag) (Y : Panel),
      K ∪ tags Y ⊆ tags Y₀ ∪ tags Y₁ → Disjoint K (tags Y) → Y.support ⊆ T →
      Generated S K (old (truth P) ∪ (labels (White.labels L K) A ∪ F)) →
      cmi f (old (truth P)) (labels (White.labels L K) A ∪ F) (old Y.read) ≤ b) :
    Comparison f (old (truth P)) (labels (White.labels L (tags Y₀ ∪ tags Y₁)) A)
      F B H p (e + 2 * b) := by
  obtain ⟨V,W,hv,hw,hv',hw',he⟩ := split Y₀ Y₁ T
  have h₁ := cost _ V (subset_union_left.trans_eq he) hv' hv hg
  have s₁ := (s.restore hs (Magnetic.old_disjoint (truth_read P V)) hp hu).weaken
    (add_le_add_right h₁ _)
  have hg' := hg.add V
  rw [show ∀ D G : Finset Entry, old (truth P) ∪ (D ∪ G) ∪ old V.read =
      old (truth P) ∪ (D ∪ old V.read ∪ G) by intros; ac_rfl, labels_add] at hg'
  rw [labels_add] at s₁
  have h₂ := cost _ W he.le hw' hw hg'
  have s₂ := (s₁.restore hs (Magnetic.old_disjoint (truth_read P W)) hp hu).weaken
    (add_le_add_right h₂ _)
  rwa [labels_add, he, add_assoc e, ← two_mul] at s₂

theorem limited_subset (h : Limited D Z) (hk : K ⊆ D) : Limited K Z := by
  refine ⟨fun j hj => h.1 j (hk hj), fun x => ?_⟩
  apply le_trans _ (h.2 x)
  exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hk) fun i hi _ =>
    h.1 i (mem_filter.mp hi).1

theorem weight_bound (Y : Panel) (h : Limited D Z) (hy : tags Y ⊆ D) :
    ∀ x ∈ Y.support, Y.weight x ∈ Set.Icc 0 Z := by
  intro x hx
  have hj : (x,Y.weight x) ∈ D := hy (mem_image_of_mem (fun t => (t,Y.weight t)) hx)
  refine ⟨h.1 _ hj, ?_⟩
  exact (single_le_sum (f := Prod.snd) (s := D.filter fun j => j.1 = x)
    (fun j h' => h.1 j (mem_filter.mp h').1) (mem_filter.mpr ⟨hj,rfl⟩)).trans (h.2 x)

theorem Generated.inside (h : Generated S K F) (hs : S ⊆ U)
    (hk : ∀ j ∈ K, j.1 ∈ U) : Magnetic.Inside U F := by
  rintro ((x|j)|j) hi y hy
  · have : y = x := mem_singleton.mp hy
    exact this.symm ▸ hs (h.1 (mem_toLeft.mpr (mem_toLeft.mpr hi)))
  · have : y = j.1 := mem_singleton.mp hy
    exact this.symm ▸ hk j (h.2.1 (mem_toRight.mpr (mem_toLeft.mpr hi)))
  exact hs (h.2.2 j (mem_toRight.mpr hi) hy)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
