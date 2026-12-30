module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Near.Reduce
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Sheet.Tail
import Mathlib.Tactic.Linarith

/-! A panel error measured on a local window controls every
outside reading on a larger resampled region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open Equator.Window
open Equator.Window.Ramp (Label Panel sites truth ball Gap)
open Equator.Window.Ramp.Shell (H H_of_subset Auxiliary.error)
open Equator.Prior.Sheet (window window_core cube_mono)
open Stress.Fixed.Construction.Displacement.Report

variable {β X : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {N P Q U V J : Finset Site} {A B D : Finset Label}

private theorem shrink (hn : N ⊆ U) (ha : sites A ⊆ N) (hb : sites B ⊆ N)
    (hd : sites D ⊆ N) : cmi (H μ X U) A D B = cmi (H μ X N) A D B := by
  have he (L : Finset Label) (hl : sites L ⊆ N) : H μ X U L = H μ X N L :=
    (H_of_subset μ X (hl.trans hn)).trans (H_of_subset μ X hl).symm
  have h₁ : sites (A ∪ D) ⊆ N := by rw [Ramp.sites_union]; exact union_subset ha hd
  have h₂ : sites (D ∪ B) ⊆ N := by rw [Ramp.sites_union]; exact union_subset hd hb
  have h₃ : sites (A ∪ D ∪ B) ⊆ N := by rw [Ramp.sites_union]; exact union_subset h₁ hb
  rw [cmi, cmi, he _ h₁, he _ h₂, he _ hd, he _ h₃]

private theorem through (hμ : InRegion β U μ) (hn : N ⊆ U) (hv : neighborhood V ⊆ N)
    (hp : P ⊆ V) (hd : sites D ⊆ N) (ha : sites A ⊆ U \ V) (hb : sites B ⊆ U \ V) :
    cmi (H μ X U) (truth P) (D ∪ A) B ≤ cmi (H μ X N) (truth P) D (truth (N \ V)) := by
  have hvn := (subset_neighborhood V).trans hv
  have hu : Disjoint P (U \ V) := disjoint_sdiff.mono_left hp
  apply (Detect.Window.Ramp.Shell.through (hμ _ (Subset.refl _)).window X hu ha hb).trans
  have hz : cmi (H μ X U) (truth P) (D ∪ truth (N \ V)) (truth (U \ N)) ≤ 0 := by
    rw [union_comm D]
    refine Detect.Window.Ramp.Shell.frozen hμ X (hvn.trans hn) (sdiff_subset.trans hn) hp
      sdiff_subset (disjoint_sdiff.mono_left hvn) (hv.trans ?_) (hd.trans hn)
    rw [sdiff_union_of_subset hvn]
  have he : U \ V = N \ V ∪ U \ N := by
    ext i
    simp only [mem_sdiff, mem_union]
    by_cases h : i ∈ N
    · simp [h,hn h]
    simp [h,mt (@hvn i) h]
  rw [he, Ramp.truth_union, cmi_chain]
  refine (add_le_of_nonpos_right hz).trans_eq (shrink hn ?_ ?_ hd)
  · rw [Ramp.sites_truth]; exact hp.trans hvn
  rw [Ramp.sites_truth]; exact sdiff_subset

variable {r : ℕ} {c : Site} {Y : Panel}

theorem ball_two (c : Site) (r : ℕ) : ball c r 2 = move c (box (2*r)) := by
  unfold ball
  rw [show (2:ℝ) * r = ↑(2*r) by norm_cast, Nat.floor_natCast]

def full (c : Site) (r : ℕ) : Gap c r ∅ :=
  ⟨1,2,le_rfl,by norm_num,le_rfl,move c (box r), window c r \ move c (box (2*r)),
    by simp [ball],by rw [ball_two]; exact sdiff_disjoint,by simp,by simp⟩

theorem full_width (c : Site) (r : ℕ) : (full c r).width = 1 := by norm_num [Gap.width,full]

theorem full_band (c : Site) (r : ℕ) :
    (full c r).band = move c (box (2*r)) \ move c (box r) := by
  change ball c r 2 \ ball c r 1 = _
  rw [ball_two,show ball c r 1 = move c (box r) by simp [ball]]

theorem localize (hμ : InRegion β U μ) (hr : 0 < r) (hw : window c r ⊆ U) (hj : J ⊆ U)
    (hp : P ⊆ move c (box r)) (hy : Y.support ⊆ move c (box (2*r)))
    (hb : sites B ⊆ U \ move c (box (2*r))) :
    cmi (H μ X U) (truth P) (truth J ∪ Y.read) B ≤
      Auxiliary.error μ X (window c r) (truth (J ∩ window c r)) (full c r) Y := by
  let V := move c (box (2*r))
  let N := window c r
  have hv : neighborhood V ⊆ N := (Ramp.neighbor_ball c (2*r)).trans (cube_mono (by omega))
  have hs := Detect.Window.Ramp.Shell.submodular (hμ _ (Subset.refl _)).window X
  have h₁ : sites (truth (J \ N)) ⊆ U \ V := by
    rw [Ramp.sites_truth]
    exact sdiff_subset_sdiff hj window_core
  have h₂ : sites (truth (J ∩ N) ∪ Y.read) ⊆ N := by
    rw [Ramp.sites_union,Ramp.sites_truth,Ramp.sites_read]
    exact union_subset inter_subset_right (hy.trans window_core)
  have h₃ : truth J ∪ Y.read = truth (J ∩ N) ∪ Y.read ∪ truth (J \ N) := by
    rw [union_right_comm,← Ramp.truth_union,union_comm (J ∩ N),sdiff_union_inter]
  have h₄ : move c (box r) ⊆ V := cube_mono (by omega)
  have h₅ : Disjoint (truth (move c (box r))) B := by
    apply disjoint_left.mpr
    intro i hi h
    exact (mem_sdiff.mp (hb (mem_image_of_mem _ h))).2
      (h₄ ((Ramp.sites_truth _).subset (mem_image_of_mem _ hi)))
  rw [h₃]
  exact (hs.cmi_mono (image_mono Sum.inl hp) (Subset.refl _) h₅).trans
    (through hμ hw hv h₄ h₂ h₁ hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet
end
