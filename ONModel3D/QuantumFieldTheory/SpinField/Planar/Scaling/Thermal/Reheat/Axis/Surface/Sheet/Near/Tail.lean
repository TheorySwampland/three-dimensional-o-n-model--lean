module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Tail
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Near
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Buffer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Density.Test
import Mathlib.Tactic.Linarith

/-! A sparse record and a candidate panel are separated by a positive
distance. The finite cover bounds their information and the positive
part of its density on every event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical
open LayerBridge.Surface (InRegion)
open Equator.Window
open Equator.Window.Ramp (Panel truth ball Gap neighbor_ball)
open Equator.Prior.Sheet (window blank blank_read window_core window_neighbors)
open Equator.Window.Ramp.Budget.Buffer
open Detect.Window.Ramp.Budget (FiniteCover Split)
open Stress.Fixed.Construction.Displacement.Report

variable {β : ℝ} {c : Site} {R : ℕ} {Λ J P W : Finset Site} {D h X : ℝ}

theorem window_region (β : ℝ) (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ) (σ : SpinConfiguration 2) :
    InRegion β (window c R) (volumeLaw β Λ 0 σ) :=
  Detect.Window.Ramp.Budget.Density.in_region σ (window_neighbors hR hΛ)

private theorem cover (hc : FiniteCover β D 3) (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ)
    (σ : SpinConfiguration 2) (hj : J ∪ P ⊆ window c R) (hh : 0 < h) (hu : h ≤ 1)
    (hw : W ⊆ move c (box (2*R))) (hs : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*R) ≤ dist x y) :
    Nonempty (Split β (volumeLaw β Λ 0 σ) (outside (J ∪ P) W blank.support (h*R))
      (inside W blank.support (h*R)) (D * (1/h)^3)) := by
  have hl : 0 < h * R := mul_pos hh (Nat.cast_pos.mpr hR)
  have h₁ : outside (J ∪ P) W blank.support (h*R) ⊆ window c R :=
    union_subset hj ((filter_subset _ _).trans (empty_subset _))
  have h₂ : inside W blank.support (h*R) ⊆ window c R :=
    union_subset (hw.trans window_core) ((filter_subset _ _).trans (empty_subset _))
  exact hc R hR c _ _ Λ σ h hh hu
    (local_cube hl.le (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hw)
    (fun x hx y hy => (remain hl.le hs x hx y hy).trans_eq (dist_eq_norm x y))
    ((Layer.Ramp.neighbors (union_subset h₁ h₂)).trans (window_neighbors hR hΛ))

private theorem side_blank (l : ℝ) : part blank (side W blank.support l) = blank := by
  have h : side W blank.support l = ∅ := subset_empty.mp side_subset
  unfold part
  rw [h]
  rfl

theorem tail (hc : FiniteCover β D 3) (hd : 0 ≤ D) (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ)
    (σ : SpinConfiguration 2) (hj : J ∪ P ⊆ window c R) (hh : 0 < h) (hu : h ≤ 1)
    (hw : W ⊆ move c (box (2*R))) (hs : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*R) ≤ dist x y)
    (e : Set Ramp.White.Sample) :
    (∫ q in e, max (Detect.Window.Ramp.Budget.Centered.increment β (volumeLaw β Λ 0 σ) X (window c R) J P W blank q) 0
      ∂Ramp.White.law (volumeLaw β Λ 0 σ) X) ≤
      (D * (1/h)^3 + 12) * Real.sqrt ((Ramp.White.law (volumeLaw β Λ 0 σ) X).real e) := by
  obtain ⟨s⟩ := cover hc hR hΛ σ hj hh hu hw hs
  have hm := Detect.Window.Ramp.Budget.Centered.event (F := 0) (window_region β hR hΛ σ) X blank
    (mul_pos hh (Nat.cast_pos.mpr hR)) hs hj (hw.trans window_core) (empty_subset _) s
    (by positivity) (fun E => by
      simp [Detect.Window.Ramp.Budget.Centered.middle,side_blank]) e
  rwa [add_zero] at hm

theorem price (hc : FiniteCover β D 3) (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ)
    (σ : SpinConfiguration 2) (hj : J ∪ P ⊆ window c R) (hh : 0 < h) (hu : h ≤ 1)
    (hw : W ⊆ move c (box (2*R))) (hs : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*R) ≤ dist x y) :
    cmi (Ramp.Shell.H (volumeLaw β Λ 0 σ) X (window c R)) (truth P) (truth J) (truth W) ≤
      D * (1/h)^3 := by
  obtain ⟨s⟩ := cover hc hR hΛ σ hj hh hu hw hs
  have hm := Detect.Window.Ramp.Budget.Buffer.charge (window_region β hR hΛ σ) X blank
    (mul_pos hh (Nat.cast_pos.mpr hR)) hs hj (hw.trans window_core) (empty_subset _) s
  have he : (part blank (center W blank.support (h*R))).read = ∅ := by
    have h : center W blank.support (h*R) = ∅ := subset_empty.mp sdiff_subset
    unfold part
    rw [h]
    simp [Panel.read]
  rw [blank_read,union_empty,Ramp.Budget.Buffer.price,he] at hm
  simpa [cmi] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
