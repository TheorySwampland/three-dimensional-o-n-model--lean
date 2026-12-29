module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Centered
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Step
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Cell
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A window inside a larger finite volume, with no old white
panel. Product domination bounds the information of a separated set
of candidate sites and its positive density on every event. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Critical
open LayerBridge.Surface (InRegion)
open Window
open Window.Ramp (Panel truth ball Gap neighbor_ball)
open Window.Ramp.Budget (FiniteCover Split Centered.increment)
open Window.Ramp.Budget.Buffer
open Stress.Fixed.Construction.Displacement.Report

variable {c : Site} {R : ℕ} {Λ J P W : Finset Site} {D h X : ℝ}

/-- All observations are restricted to this cube. -/
def window (c : Site) (R : ℕ) : Finset Site := move c (box (7*R))

/-- The panel without any reading. -/
def blank : Panel := ⟨∅,fun _ => 0⟩

theorem blank_read : blank.read = ∅ := by simp [blank,Panel.read]

theorem cube_mono {a b : ℕ} (h : a ≤ b) : move c (box a) ⊆ move c (box b) :=
  map_subset_map.mpr ((monotone_nat_of_le_succ PhaseDiagram.Pressure.box_succ) h)

theorem window_core : move c (box (2*R)) ⊆ window c R := cube_mono (by omega)

theorem window_neighbors (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ) :
    neighborhood (window c R) ⊆ Λ :=
  (neighbor_ball c (7*R)).trans ((cube_mono (by omega)).trans hΛ)

theorem window_subset (hΛ : move c (box (20*R)) ⊆ Λ) : window c R ⊆ Λ :=
  (cube_mono (by omega)).trans hΛ

theorem window_region (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ) (σ : SpinConfiguration 2) :
    InRegion betaChi (window c R) (volumeLaw betaChi Λ 0 σ) :=
  Ramp.Budget.Density.in_region σ (window_neighbors hR hΛ)

private theorem cover (hc : FiniteCover D 3) (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ)
    (σ : SpinConfiguration 2) (hj : J ∪ P ⊆ window c R) (hh : 0 < h) (hu : h ≤ 1)
    (hw : W ⊆ move c (box (2*R))) (hs : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*R) ≤ dist x y) :
    Nonempty (Split (volumeLaw betaChi Λ 0 σ) (outside (J ∪ P) W blank.support (h*R))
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

theorem tail (hc : FiniteCover D 3) (hd : 0 ≤ D) (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ)
    (σ : SpinConfiguration 2) (hj : J ∪ P ⊆ window c R) (hh : 0 < h) (hu : h ≤ 1)
    (hw : W ⊆ move c (box (2*R))) (hs : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*R) ≤ dist x y)
    (e : Set Ramp.White.Sample) :
    (∫ q in e, max (Centered.increment (volumeLaw betaChi Λ 0 σ) X (window c R) J P W blank q) 0
      ∂Ramp.White.law (volumeLaw betaChi Λ 0 σ) X) ≤
      (D * (1/h)^3 + 12) * Real.sqrt ((Ramp.White.law (volumeLaw betaChi Λ 0 σ) X).real e) := by
  obtain ⟨s⟩ := cover hc hR hΛ σ hj hh hu hw hs
  have hm := Ramp.Budget.Centered.event (F := 0) (window_region hR hΛ σ) X blank
    (mul_pos hh (Nat.cast_pos.mpr hR)) hs hj (hw.trans window_core) (empty_subset _) s
    (by positivity) (fun E => by
      simp [Ramp.Budget.Centered.middle,side_blank]) e
  rwa [add_zero] at hm

theorem price (hc : FiniteCover D 3) (hR : 0 < R) (hΛ : move c (box (20*R)) ⊆ Λ)
    (σ : SpinConfiguration 2) (hj : J ∪ P ⊆ window c R) (hh : 0 < h) (hu : h ≤ 1)
    (hw : W ⊆ move c (box (2*R))) (hs : ∀ x ∈ W, ∀ y ∈ J ∪ P, 3*(h*R) ≤ dist x y) :
    cmi (Ramp.Shell.H (volumeLaw betaChi Λ 0 σ) X (window c R)) (truth P) (truth J) (truth W) ≤
      D * (1/h)^3 := by
  have hm := finite σ X blank hc hR hh hu (window_region hR hΛ σ) (window_neighbors hR hΛ)
    hs hj (hw.trans window_core) (empty_subset _) hw
  have he : (part blank (center W blank.support (h*R))).read = ∅ := by
    have h : center W blank.support (h*R) = ∅ := subset_empty.mp sdiff_subset
    unfold part
    rw [h]
    simp [Panel.read]
  rw [blank_read,union_empty,Ramp.Budget.Buffer.price,he] at hm
  simpa [cmi] using hm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Prior.Sheet
end
