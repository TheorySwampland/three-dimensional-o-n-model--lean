module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Label
import Mathlib.Tactic.Ring

/-! The Gaussian entries cancel against their joint likelihood once
all underlying spins are read. The separated spin comparison then
bounds the smaller, privately processed records. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian LayerBridge.Surface

variable {ν : Channel.State} {X b : ℝ} {U V W A B : Finset Site} {F N : Finset Tag}

theorem joint (X : ℝ) (hν : ResamplesWindow betaChi U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : ∀ j ∈ F ∪ N, j.1 ∈ U) :
    Reading ν X (labels A F ∪ labels B N) (logDensity ν X U (A ∪ B) (F ∪ N)) := by
  rw [← labels_union]
  exact reading X hν (union_subset ha hb) hd

theorem exact_pair (X : ℝ) (hν : InRegion betaChi U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint F N)
    (s : Split ν A B b) (h : 0 ≤ b) :
    Estimate ν X (shared (logDensity ν X A A F) (logDensity ν X B B N)
      (logDensity ν X (A ∪ B) (A ∪ B) (F ∪ N))) (b + 4) := by
  have he : shared (logDensity ν X A A F) (logDensity ν X B B N)
      (logDensity ν X (A ∪ B) (A ∪ B) (F ∪ N)) = fun p => info ν A B p.1 := by
    funext p
    rw [shared, whole, whole, whole, sum_union hd, info]
    ring
  rw [he]
  exact split_bound X (hν A ha).window (hν B hb).window s h

theorem cut (X : ℝ) (hν : InRegion betaChi U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint A B)
    (hv : V ⊆ A) (hw : W ⊆ B) (hf : ∀ j ∈ F, j.1 ∈ A) (hn : ∀ j ∈ N, j.1 ∈ B)
    (s : Split ν A B b) (h : 0 ≤ b) :
    Estimate ν X (shared (logDensity ν X U V F) (logDensity ν X U W N)
      (logDensity ν X U (V ∪ W) (F ∪ N))) (b + 8) := by
  have ht := tag_disjoint hd hf hn
  have hu := (hν U (Subset.refl _)).window
  have hd' := tag_both hf hn
  have hU := union_subset ha hb
  have hD : ∀ j ∈ F ∪ N, j.1 ∈ U := fun j hj => hU (hd' j hj)
  have hv' := hv.trans ha
  have h₁ := reading X (hν A ha).window (Subset.refl _) hf
  have h₂ := reading X (hν B hb).window (Subset.refl _) hn
  have h₃ := joint X (hν _ hU).window subset_union_left subset_union_right hd'
  have h₄ := reading X hu hv' (D := F) (fun j hj => ha (hf j hj))
  have h₅ := reading X hu (hw.trans hb) (D := N) (fun j hj => hb (hn j hj))
  rw [show b + 8 = b + 4 + 4 by ring]
  exact trim h₁ h₂ h₃ h₄ h₅ (joint X hu hv' (hw.trans hb) hD) (joint X hu hv' hb hD)
    (labels_disjoint hd ht) (labels_subset hv (Subset.refl _)) (labels_subset hw (Subset.refl _))
    (exact_pair X hν ha hb ht s h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
end
