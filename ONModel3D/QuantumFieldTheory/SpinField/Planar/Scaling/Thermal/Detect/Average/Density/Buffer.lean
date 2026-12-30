module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Partition the pre-existing panel according to distance from the
candidate set, in every row. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget

section

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report

open LayerBridge.Surface (InRegion)
open scoped Classical

namespace Buffer
open Scaling.Equator.Window.Ramp.Budget.Buffer

variable {ν : Channel.State} {J P Q U V W S : Finset Site}
    {r p : ℕ} {c : Site} {l h C : ℝ}

theorem charge (hν : LayerBridge.Surface.InRegion β U ν) (X : ℝ) (Y : Panel) (hl : 0 < l)
    (hv : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*l ≤ dist x y)
    (ha : J ∪ P ⊆ U) (hw : W ⊆ U) (hs : Y.support ⊆ U)
    (s : Split β ν (Buffer.outside (J ∪ P) W Y.support l) (inside W Y.support l) C) :
    cmi (Shell.H ν X U) (truth P) (truth J ∪ Y.read) (truth W) ≤
      C + price ν X U (J ∪ P) W Y l := by
  let A := truth J ∪ (Buffer.part Y (far W Y.support l)).read
  let B := (Buffer.part Y (near W Y.support l)).read
  let D := (Buffer.part Y (center W Y.support l)).read

  have hA : sites A ⊆ Buffer.outside (J ∪ P) W Y.support l := by
    unfold A
    rw [sites_union, sites_truth, sites_read]
    exact union_subset_union subset_union_left (Subset.refl _)
  have hB : sites B ⊆ inside W Y.support l := by
    unfold B
    rw [sites_read]
    exact subset_union_right
  have h₁ : Buffer.outside (J ∪ P) W Y.support l ⊆ U :=
    union_subset ha ((filter_subset _ _).trans hs)
  have h₂ : inside W Y.support l ⊆ U :=
    union_subset hw ((filter_subset _ _).trans hs)
  have hd : Disjoint (Buffer.outside (J ∪ P) W Y.support l) (inside W Y.support l) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    exact hl.not_ge ((remain hl.le hv x hy x hx).trans_eq (dist_self x))
  have he : (A ∪ truth P) ∪ (B ∪ truth W) =
      truth (J ∪ P ∪ W) ∪ (Buffer.part Y (side W Y.support l)).read := by
    simp only [A, B, truth_union, side, part_union]
    ac_rfl
  have hf : Disjoint ((A ∪ truth P) ∪ (B ∪ truth W)) D := by
    rw [he]
    exact disjoint_union_left.mpr ⟨truth_read _ _, read_disjoint disjoint_sdiff⟩
  have hg : truth J ∪ Y.read = A ∪ B ∪ D := by
    rw [split Y W l, side, part_union]
    unfold A B D
    ac_rfl
  have hh := s.condition hν X h₁ h₂ hd
    (show P ⊆ Buffer.outside (J ∪ P) W Y.support l from subset_union_right.trans subset_union_left)
    (show W ⊆ inside W Y.support l from subset_union_left) hA hB hf
  rw [he] at hh
  rw [hg]
  exact hh

theorem finite {Λ : Finset Site} (σ : SpinConfiguration 2) (X : ℝ) (Y : Panel)
    (hC : FiniteCover β C p) (hr : 0 < r) (hh : 0 < h) (hu : h ≤ 1)
    (hν : LayerBridge.Surface.InRegion β U (volumeLaw β Λ 0 σ)) (hi : neighborhood U ⊆ Λ)
    (hv : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*r) ≤ dist x y)
    (ha : J ∪ P ⊆ U) (hw : W ⊆ U) (hs : Y.support ⊆ U)
    (hc : W ⊆ move c (box (2*r))) :
    cmi (Shell.H (volumeLaw β Λ 0 σ) X U) (truth P) (truth J ∪ Y.read) (truth W) ≤
      C * (1/h)^p + price (volumeLaw β Λ 0 σ) X U (J ∪ P) W Y (h*r) := by
  have hl : 0 < h * r := mul_pos hh (Nat.cast_pos.mpr hr)
  have h₁ : Buffer.outside (J ∪ P) W Y.support (h*r) ⊆ U :=
    union_subset ha ((filter_subset _ _).trans hs)
  have h₂ : inside W Y.support (h*r) ⊆ U :=
    union_subset hw ((filter_subset _ _).trans hs)
  obtain ⟨s⟩ := hC r hr c _ _ Λ σ h hh hu
    (local_cube hl.le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hc)
    (fun x hx y hy => (remain hl.le hv x hx y hy).trans_eq (dist_eq_norm x y))
    ((Layer.Ramp.neighbors (union_subset h₁ h₂)).trans hi)
  exact charge hν X Y hl hv ha hw hs s

end Buffer

end
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Centered

section

variable {β : ℝ}

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian LayerBridge.Surface

variable {ν : Channel.State} {X b : ℝ} {U V W A B : Finset Site} {F N : Finset Tag}

theorem joint (X : ℝ) (hν : ResamplesWindow β U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : ∀ j ∈ F ∪ N, j.1 ∈ U) :
    Centered.Reading ν X (labels A F ∪ labels B N) (logDensity β ν X U (A ∪ B) (F ∪ N)) := by
  rw [← labels_union]
  exact reading X hν (union_subset ha hb) hd

theorem exact_pair (X : ℝ) (hν : LayerBridge.Surface.InRegion β U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint F N)
    (s : Split β ν A B b) (h : 0 ≤ b) :
    Estimate ν X (shared (logDensity β ν X A A F) (logDensity β ν X B B N)
      (logDensity β ν X (A ∪ B) (A ∪ B) (F ∪ N))) (b + 4) := by
  have he : shared (logDensity β ν X A A F) (logDensity β ν X B B N)
      (logDensity β ν X (A ∪ B) (A ∪ B) (F ∪ N)) = fun p => info β ν A B p.1 := by
    funext p
    rw [shared, whole, whole, whole, sum_union hd, info]
    ring
  rw [he]
  exact split_bound X (hν A ha).window (hν B hb).window s h

theorem cut (X : ℝ) (hν : LayerBridge.Surface.InRegion β U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint A B)
    (hv : V ⊆ A) (hw : W ⊆ B) (hf : ∀ j ∈ F, j.1 ∈ A) (hn : ∀ j ∈ N, j.1 ∈ B)
    (s : Split β ν A B b) (h : 0 ≤ b) :
    Estimate ν X (shared (logDensity β ν X U V F) (logDensity β ν X U W N)
      (logDensity β ν X U (V ∪ W) (F ∪ N))) (b + 8) := by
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

end

section

variable {β : ℝ}

open MeasureTheory Finset White
open StatisticalMechanics NonGaussian LayerBridge.Surface

variable {ν : Channel.State} {X b H : ℝ} {U V W J A B : Finset Site} {D F N : Finset Tag}

theorem join (X : ℝ) (hν : LayerBridge.Surface.InRegion β U ν)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint A B)
    (hj : J ⊆ V) (hv : V ⊆ A) (hw : W ⊆ B)
    (hf : ∀ j ∈ F, j.1 ∈ A) (hn : ∀ j ∈ N, j.1 ∈ B)
    (hs : F ∪ N ⊆ D) (hu : ∀ j ∈ D, j.1 ∈ U)
    (s : Split β ν A B b) (h : 0 ≤ b)
    (hm : Estimate ν X (fun p => logDensity β ν X U (V ∪ W) D p -
      logDensity β ν X U (V ∪ W) (F ∪ N) p) H) :
    Estimate ν X (loss (logDensity β ν X U (V ∪ W) D) (logDensity β ν X U J D)
      (logDensity β ν X U V D) (logDensity β ν X U (J ∪ W) D)) (b + 12 + H) := by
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

end

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Centered
end
