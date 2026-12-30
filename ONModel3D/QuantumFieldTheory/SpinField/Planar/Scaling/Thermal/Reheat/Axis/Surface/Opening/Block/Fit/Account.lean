module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Range
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.Coupling
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Shell.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Entropy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A panel supported by the full record has no private information
once that record is given. Pay the discarded layer by the exact
chain rule and use the same Gaussian reading on the larger record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset UniqueCFT.Entropy
open Equator.Window.Ramp (Panel truth sites truth_union sites_truth sites_read sites_union
  mem_truth truth_disjoint truth_read)
open Equator.Window.Ramp.White (H)
open Guard (information)

variable {β : Length.Band} {A B C : Finset Site} {Y : Panel} {X d : ℝ}

theorem submodular (β : Length.Band) (X : ℝ) : Submodular (H (XY.freeState β) X) := by
  have hs := Equator.Window.Ramp.White.independent.submodular
    (Infrared.Panel.Coupling.finite (Detect.Row.of_band β).free X)
  intro U V
  have hm := Finset.sum_union_inter (s₁ := U) (s₂ := V)
    (f := Equator.Window.Ramp.White.charge (XY.freeState β) X)
  unfold H
  linarith only [hm,hs U V]

private theorem marginal (β : Length.Band) (X : ℝ) (V : Finset Site) :
    H (XY.freeState β) X (truth V) =
      Detect.Displacement.Report.Layer.marginalEntropy β (XY.freeState β) V := by
  have hv : sites (truth V) ⊆ V := by simp
  rw [← Equator.Window.Ramp.Shell.H_of_subset _ X hv]
  exact Detect.Window.Ramp.Shell.spin_entropy
    (LayerBridge.Surface.inRegion_of_gibbs (Detect.Row.of_band β).gibbs V) X (Subset.refl _)

private theorem exact_cost (β : Length.Band) (X : ℝ) (P Q J : Finset Site) :
    cmi (H (XY.freeState β) X) (truth P) (truth J) (truth Q) = information β J P Q := by
  unfold cmi information Detect.Displacement.Report.Layer.cmi
  simp only [← truth_union, marginal]
  rw [union_comm P J]
  ring

private theorem generate (β : Length.Band) (X : ℝ) {T : Finset Equator.Window.Ramp.Label}
    (h : ∀ i ∈ sites Y.read, Sum.inl i ∈ T) :
    H (XY.freeState β) X (T ∪ Y.read) = H (XY.freeState β) X T := by
  let U := sites (T ∪ Y.read)
  have ht : sites T ⊆ U := by
    unfold U
    rw [sites_union]
    exact subset_union_left
  rw [← Equator.Window.Ramp.Shell.H_of_subset _ X (Subset.refl U),
    ← Equator.Window.Ramp.Shell.H_of_subset _ X ht]
  exact Detect.Window.Ramp.Shell.generate
    (resamplesWindow_of_gibbs (Detect.Row.of_band β).gibbs U) X h

private theorem known (β : Length.Band) (X : ℝ) (B : Finset Site) (hs : Y.support ⊆ A) :
    cmi (H (XY.freeState β) X) (truth B) (truth A) Y.read = 0 := by
  have hy : ∀ i ∈ sites Y.read, Sum.inl i ∈ truth A := by
    rw [sites_read]
    exact fun i hi => (mem_truth i A).mpr (hs hi)
  rw [cmi, generate β X hy, generate β X (fun i hi => mem_union_right _ (hy i hi))]
  ring

/-- The panel can depend on sites omitted from the narrower
rectangle C, provided they are all available in the full record A. -/
theorem account (hs : Y.support ⊆ A) (hab : Disjoint A B) (hd : 0 < d)
    (hi : information β ∅ B A ≤ information β ∅ B C + d^4/8/2)
    (hc : cmi (H (XY.freeState β) X) (truth B) Y.read (truth C) ≤ d^4/8/2) :
    Infrared.Panel.Reads (XY.freeState β) X Y A B d := by
  apply Infrared.Panel.reads (Detect.Row.of_band β).free hab hd
  rw [cmi_symm]
  let F := H (XY.freeState β) X
  have hr := Equator.Window.Ramp.reveal (submodular β X) (truth_read B Y) (truth C) (truth ∅)
  have he : cmi F (truth B) (truth ∅) Y.read + cmi F (truth B) Y.read (truth A) =
      information β ∅ B A := by
    have hp := cmi_chain F (truth B) (truth ∅) Y.read (truth A)
    have hq := cmi_chain F (truth B) (truth ∅) (truth A) Y.read
    rw [union_comm Y.read] at hp
    have hh := known β X B hs
    change cmi F (truth B) (truth A) Y.read = 0 at hh
    rw [← exact_cost β X B A ∅]
    simp only [show truth ∅ = ∅ by simp [Equator.Window.Ramp.truth],empty_union] at hp hq ⊢
    rw [hh,add_zero] at hq
    exact hp.symm.trans hq
  rw [exact_cost,show truth ∅ = ∅ by simp [Equator.Window.Ramp.truth], empty_union] at hr
  rw [show truth ∅ = ∅ by simp [Equator.Window.Ramp.truth]] at he
  unfold F at he
  linarith only [he,hr,hc,hi]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Block.Fit
