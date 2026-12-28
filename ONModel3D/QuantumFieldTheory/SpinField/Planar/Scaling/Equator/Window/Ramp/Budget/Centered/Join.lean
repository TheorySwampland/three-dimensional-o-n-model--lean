module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Cut
import Mathlib.Tactic.Ring

/-! Bound the conditional information density by the two spin blocks
and the cost of the labels left out of these blocks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian LayerBridge.Surface

variable {ν : Channel.State} {X b H : ℝ} {U V W J A B : Finset Site} {D F N : Finset Tag}

theorem join (X : ℝ) (hν : InRegion betaChi U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint A B)
    (hj : J ⊆ V) (hv : V ⊆ A) (hw : W ⊆ B)
    (hf : ∀ j ∈ F, j.1 ∈ A) (hn : ∀ j ∈ N, j.1 ∈ B)
    (hs : F ∪ N ⊆ D) (hu : ∀ j ∈ D, j.1 ∈ U)
    (s : Split ν A B b) (h : 0 ≤ b)
    (hm : Estimate ν X (fun p => logDensity ν X U (V ∪ W) D p -
      logDensity ν X U (V ∪ W) (F ∪ N) p) H) :
    Estimate ν X (loss (logDensity ν X U (V ∪ W) D) (logDensity ν X U J D)
      (logDensity ν X U V D) (logDensity ν X U (J ∪ W) D)) (b + 12 + H) := by
  have hv' := hv.trans ha
  have hw' := hw.trans hb
  have hj' := hj.trans hv'
  have hr := (hν U (Subset.refl _)).window
  have hF : F ⊆ D := subset_union_left.trans hs
  have hN : N ⊆ D := subset_union_right.trans hs
  have ht : Disjoint (labels J F) (labels W N) :=
    labels_disjoint (hd.mono (hj.trans hv) hw) (tag_disjoint hd hf hn)
  have he₁ : labels V F ∪ labels J D ⊆ labels V D :=
    union_subset (labels_subset (Subset.refl _) hF) (labels_subset hj (Subset.refl _))
  have he₂ : labels J F ∪ labels W N ⊆ labels (J ∪ W) D :=
    union_subset (labels_subset subset_union_left hF)
      (labels_subset subset_union_right hN)
  rw [show b + 12 = b + 8 + 4 by ring]
  exact condition (reading X hr hv' (D := F) (fun j he => hu j (hF he)))
    (reading X hr hw' (D := N) (fun j he => hu j (hN he)))
    (reading X hr hj' (D := F) (fun j he => hu j (hF he)))
    (reading X hr hj' hu) (reading X hr hv' hu)
    (reading X hr (union_subset hj' hw') hu) (reading X hr (union_subset hv' hw') hu)
    (labels_inter hj hF) he₁ ht he₂ (cut X hν ha hb hd hv hw hf hn s h) hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
