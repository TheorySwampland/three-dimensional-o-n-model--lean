module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far.Info
import Mathlib.Tactic.Linarith

/-! Use one panel around each small cube. The two local errors and
the information between the panels pay for the exact observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far

open Filter MeasureTheory Finset StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian (boxSum twoPoint)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (observedSites mem_observedSites through_add_real)
open Equator.Window Equator.Window.Bridge
open Equator.Window.Ramp (Panel Label truth sites)
open Equator.Prior.Sheet (Thin window window_core cube_mono)
open Detect (Row Coupling coupling_pos)
open Critical (pointDecayConstant pointDecayConstant_pos)

variable {β C D E γ N M H Q : ℝ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {r n m : ℕ} {c d : Site} {Λ S U V : Finset Site} {L R : Panel}

open UniqueCFT.Entropy (cmi cmi_symm)
open LayerBridge.Surface (InRegion)
open Ramp.Shell (H_of_subset Auxiliary.error)
open Stress.Fixed.Construction.Displacement.Report

variable {P T : Finset Site} {X : ℝ}

private theorem white (hL : L.support ⊆ U) (hR : R.support ⊆ U) (hS : S ⊆ U) :
    cmi (Ramp.Shell.H μ X U) L.read (truth S) R.read =
      cmi (Ramp.White.H μ X) L.read (truth S) R.read := by
  have hd : sites (truth S) ⊆ U := by rw [Ramp.sites_truth]; exact hS
  have ha : sites (L.read ∪ truth S) ⊆ U := by
    rw [Ramp.sites_union,Ramp.sites_read]
    exact union_subset hL hd
  have hb : sites (truth S ∪ R.read) ⊆ U := by
    rw [Ramp.sites_union,Ramp.sites_read]
    exact union_subset hd hR
  have hc : sites (L.read ∪ truth S ∪ R.read) ⊆ U := by
    rw [Ramp.sites_union,Ramp.sites_read]
    exact union_subset ha hR
  rw [cmi,cmi,H_of_subset _ _ ha,H_of_subset _ _ hb,H_of_subset _ _ hd,H_of_subset _ _ hc]

theorem read (hμ : InRegion β U μ) (hr : 1 ≤ r) (hS : S ⊆ U)
    (hl : window c r ⊆ U) (hu : window d r ⊆ U)
    (hp : P ⊆ move c (box r)) (ht : T ⊆ move d (box r))
    (hL : L.support ⊆ move c (box (2*r))) (hR : R.support ⊆ move d (box (2*r)))
    (hsep : Disjoint (move c (box (2*r))) (move d (box (2*r)))) :
    cmi (Ramp.Shell.H μ X U) (truth P) (truth S) (truth T) ≤
      Auxiliary.error μ X (window c r) (truth (S ∩ window c r)) (full c r) L +
      Auxiliary.error μ X (window d r) (truth (S ∩ window d r)) (full d r) R +
      cmi (Ramp.White.H μ X) L.read (truth S) R.read := by
  have h₁ := window_core.trans hl
  have h₂ := window_core.trans hu
  have h₃ : T ⊆ move d (box (2*r)) := ht.trans (cube_mono (by omega))
  have hb : sites (truth T) ⊆ U \ move c (box (2*r)) := by
    rw [Ramp.sites_truth]
    exact fun i hi => mem_sdiff.mpr ⟨h₂ (h₃ hi),disjoint_right.mp hsep (h₃ hi)⟩
  have ha : sites L.read ⊆ U \ move d (box (2*r)) := by
    rw [Ramp.sites_read]
    exact fun i hi => mem_sdiff.mpr ⟨h₁ (hL hi),disjoint_left.mp hsep (hL hi)⟩
  have hs := Detect.Window.Ramp.Shell.submodular (hμ _ (Subset.refl _)).window X
  have h₄ := Ramp.reveal hs (Ramp.truth_read T L) (truth P) (truth S)
  have h₅ := Ramp.reveal hs (Ramp.read_disjoint ((hsep.mono_left hL).mono_right hR))
    (truth T) (truth S)
  have h₆ := localize (X := X) hμ hr hl hS hp hL hb
  have h₇ := localize (X := X) hμ hr hu hS ht hR ha
  rw [cmi_symm _ (truth T) _ (truth P),cmi_symm _ (truth T) _ L.read,
    cmi_symm _ (truth T) _ (truth P)] at h₄
  rw [cmi_symm _ (truth T) _ L.read] at h₇
  rw [white (hL.trans h₁) (hR.trans h₂) hS] at h₅
  linarith only [h₄,h₅,h₆,h₇]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Sheet.Far
end
