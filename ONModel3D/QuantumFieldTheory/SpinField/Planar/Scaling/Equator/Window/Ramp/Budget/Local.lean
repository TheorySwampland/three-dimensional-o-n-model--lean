module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Cut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The true-record budget in a resampled subvolume. Only readings
in the intervening gap incur an extra charge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report


open LayerBridge.Exterior (read)
open LayerBridge.Surface (InRegion)

variable {ν : Channel.State} {U V W P Q : Finset Site} {b : ℝ}

theorem Density.window (p : Density V) (hν : ResamplesWindow betaChi V ν) :
    (∫ σ, Real.log (p.ratio ν σ) ∂ν.toMeasure) ≤ 0 := by
  let F : C(Pattern 2 V, ℝ) := ⟨fun x => p.f x / windowDensity 2 V (betaChi, ν) x,
    p.f.continuous.div (windowDensity 2 V _).continuous fun _ => (windowDensity_pos _ _ _).ne'⟩
  have he : (∫ σ, p.ratio ν σ ∂ν.toMeasure) = 1 := by
    change (∫ σ, observe F σ ∂ν.toMeasure) = 1
    rw [integral_windowDensity hν]
    exact (integral_congr_ae (ae_of_all _ fun x =>
      div_mul_cancel₀ (p.f x) (windowDensity_pos betaChi ν x).ne')).trans p.mass
  have hi := (p.continuous_ratio ν).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h := integral_mono (p.log_int ν) (hi.sub (integrable_const (1 : ℝ)))
    (fun σ => Real.log_le_sub_one_of_pos (p.ratio_pos ν σ))
  simp only [Pi.sub_apply] at h
  rw [integral_sub hi (integrable_const _), he] at h
  simpa using h

theorem Split.window (s : Split ν V W b)
    (hv : ResamplesWindow betaChi V ν) (hw : ResamplesWindow betaChi W ν) :
    Layer.cmi ν ∅ V W ≤ b := by

  have hp := s.first.log_int ν
  have hq := s.second.log_int ν
  have hi : Integrable (fun σ => b + Real.log (s.first.ratio ν σ)) ν.toMeasure :=
    (integrable_const _).add hp
  have he := integral_mono (info_int ν V W) (hi.add hq) s.compare
  simp only [Pi.add_apply] at he
  rw [integral_info, integral_add hi hq, integral_add (integrable_const _) hp,
    integral_const, probReal_univ, one_smul] at he
  exact he.trans (by linarith only [s.first.window hv, s.second.window hw])

theorem Split.local_cost (s : Split ν V W b) (hν : InRegion betaChi U ν)
    (X : ℝ) (hv : V ⊆ U) (hw : W ⊆ U) :
    cmi (Shell.H ν X U) (truth V) ∅ (truth W) ≤ b := by
  have he := s.window (hν V hv).window (hν W hw).window
  simp only [Layer.cmi, empty_union] at he
  have hz : Shell.H ν X U ∅ = Layer.marginalEntropy ν ∅ := by
    simpa only [truth, image_empty] using Shell.spin_entropy hν X (empty_subset _)
  rw [cmi, union_empty, empty_union, ← truth_union, Shell.spin_entropy hν X hv,
    Shell.spin_entropy hν X hw, hz, Shell.spin_entropy hν X (union_subset hv hw)]
  linarith only [he]

private theorem join {S : Finset Label → ℝ} (h : Submodular S)
    {A B D : Finset Label} (hd : Disjoint (A ∪ B) D) :
    cmi S A D B ≤ cmi S A ∅ B + cmi S (A ∪ B) ∅ D := by
  obtain ⟨ha,hb⟩ := disjoint_union_left.mp hd
  have h₁ := h.cmi_nonneg_of_disjoint (B := ∅) ha
  have h₂ := h.cmi_nonneg_of_disjoint (B := ∅) hb

  simp only [cmi, union_empty, empty_union] at h₁ h₂ ⊢
  rw [union_comm D B, show A ∪ D ∪ B = A ∪ B ∪ D by ac_rfl]
  linarith only [h₁, h₂]


theorem disjoint_sites {A B : Finset Label} (hd : Disjoint V W)
    (ha : sites A ⊆ V) (hb : sites B ⊆ W) : Disjoint A B := by
  exact disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp hd (ha (mem_image_of_mem _ hx)) (hb (mem_image_of_mem _ hy))

private theorem promote (hν : ResamplesWindow betaChi U ν) (X : ℝ)
    {A B : Finset Label} (hd : Disjoint V W)
    (ha : sites A ⊆ V) (hb : sites B ⊆ W) :
    cmi (Shell.H ν X U) A ∅ B ≤ cmi (Shell.H ν X U) A ∅ (truth W) := by
  have h := reveal (Shell.submodular hν X) (disjoint_sites hd ha (sites_truth W).subset)
    B ∅
  have he : cmi (Shell.H ν X U) A (∅ ∪ truth W) B = 0 :=
    Shell.private_channels hν X A fun _ hi => mem_union_right _ ((mem_truth _ _).mpr (hb hi))
  rwa [he, add_zero] at h

theorem Split.records (s : Split ν V W b) (hν : InRegion betaChi U ν)
    (X : ℝ) (hv : V ⊆ U) (hw : W ⊆ U) (hd : Disjoint V W) {A B : Finset Label}
    (ha : sites A ⊆ V) (hb : sites B ⊆ W) :
    cmi (Shell.H ν X U) A ∅ B ≤ b := by
  have hr := (hν U (Subset.refl _)).window
  apply (promote hr X hd ha hb).trans
  rw [cmi_symm]
  apply (promote hr X hd.symm (sites_truth _).subset ha).trans
  rw [cmi_symm]
  exact s.local_cost hν X hv hw


/-- Preserve the actual private observations on the two sides when
estimating the price of the intermediate reports. Replacing those
observations by their underlying spins could destroy the separation. -/
theorem Split.condition (s : Split ν V W b) (hν : InRegion betaChi U ν)
    (X : ℝ) (hv : V ⊆ U) (hw : W ⊆ U) (hd : Disjoint V W)
    (hp : P ⊆ V) (hq : Q ⊆ W) {A B D : Finset Label}
    (ha : sites A ⊆ V) (hb : sites B ⊆ W)
    (he : Disjoint ((A ∪ truth P) ∪ (B ∪ truth Q)) D) :
    cmi (Shell.H ν X U) (truth P) (A ∪ B ∪ D) (truth Q) ≤
      b + cmi (Shell.H ν X U) ((A ∪ truth P) ∪ (B ∪ truth Q)) ∅ D := by
  have hr := Shell.submodular (hν U (Subset.refl _)).window X
  have hl : sites (A ∪ truth P) ⊆ V := by
    rw [sites_union, sites_truth]; exact union_subset ha hp
  have ht : sites (B ∪ truth Q) ⊆ W := by
    rw [sites_union, sites_truth]; exact union_subset hb hq
  have h₁ : truth P ∩ B ⊆ D ∪ A := by
    rw [disjoint_iff_inter_eq_empty.mp
      (disjoint_sites hd ((sites_truth _).subset.trans hp) hb)]
    exact empty_subset _
  have h₂ : (B ∪ truth Q) ∩ A ⊆ D := by
    rw [disjoint_iff_inter_eq_empty.mp (disjoint_sites hd.symm ht ha)]
    exact empty_subset _
  rw [show A ∪ B ∪ D = D ∪ A ∪ B by ac_rfl]
  apply (hr.cmi_le_chain h₁).trans
  rw [cmi_symm]
  apply (hr.cmi_le_chain h₂).trans
  rw [cmi_symm]
  exact (join hr he).trans (add_le_add (s.records hν X hv hw hd hl ht) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget
end
