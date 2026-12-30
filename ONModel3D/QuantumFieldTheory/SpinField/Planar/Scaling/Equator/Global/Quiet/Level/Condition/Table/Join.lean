module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Condition.Table.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Meeting
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Entropy
import Mathlib.Tactic.Linarith

/-! Two screens suffice to compare the information in true readings
with the information in their Gaussian reports. Each screen is tested
against its own exterior with only the interior pins given. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Table

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Equator.Window.Ramp

variable {E : Type} [Fintype E] {Λ I J S P Q : Finset Site} {L R : Panel}
    (g : NonGaussian.Bridge.Graph ↥Λ E) (σ : SpinConfiguration 2) (X : ℝ)

local notation "μ" => graphLaw g σ

private theorem through (hi : I ⊆ Λ) (hp : P ⊆ I) (hs : S ⊆ Λ) (hl : L.support ⊆ I)
    {A : Finset Label} (ha : sites A ⊆ Λ \ I) :
    cmi (Shell.H μ X Λ) (truth P) (truth S ∪ L.read) A ≤
      cmi (White.H μ X) (truth P) (truth (S ∩ I) ∪ L.read) (truth (Λ \ I)) := by
  have he : sites (truth (S \ I) ∪ A) ⊆ Λ \ I := by
    rw [sites_union,sites_truth]
    exact union_subset (sdiff_subset_sdiff hs (Subset.refl _)) ha
  have hm : cmi (Shell.H μ X Λ) (truth P) (truth (S ∩ I) ∪ L.read ∪ truth (Λ \ I))
      (truth (S \ I) ∪ A) = 0 :=
    private_channels g σ X _ fun i h => mem_union_right _ ((mem_truth _ _).mpr (he h))
  have h := process (submodular g σ X) (truth_disjoint (disjoint_sdiff.mono_left hp))
    (truth_disjoint (disjoint_sdiff.mono_left hp)) hm
  have hj : truth (S ∩ I) ∪ L.read ∪ truth (S \ I) = truth S ∪ L.read := by
    rw [union_right_comm,← truth_union,union_comm (S ∩ I),sdiff_union_inter]
  rw [hj,Shell.cmi_eq μ X (L := truth P) (R := truth (Λ \ I))
    (by rw [sites_truth]; exact hp.trans hi)
    (by rw [sites_union,sites_truth,sites_read]; exact union_subset (inter_subset_left.trans hs) (hl.trans hi))
    (by rw [sites_truth]; exact sdiff_subset)] at h
  exact h

theorem join (hi : I ⊆ Λ) (hj : J ⊆ Λ) (hd : Disjoint I J) (hs : S ⊆ Λ)
    (hp : P ⊆ I) (hq : Q ⊆ J) (hl : L.support ⊆ I) (hr : R.support ⊆ J) :
    cmi (White.H μ X) (truth P) (truth S) (truth Q) ≤
      cmi (White.H μ X) (truth P) (truth (S ∩ I) ∪ L.read) (truth (Λ \ I)) +
      cmi (White.H μ X) (truth Q) (truth (S ∩ J) ∪ R.read) (truth (Λ \ J)) +
      cmi (White.H μ X) L.read (truth S) R.read := by
  let H := Shell.H μ X Λ
  have h := submodular g σ X
  have hlr : Disjoint L.read R.read := read_disjoint (hd.mono hl hr)
  have h₁ := reveal h (truth_read Q L) (truth P) (truth S)
  have h₂ := reveal h hlr (truth Q) (truth S)
  have h₃ := through g σ X hi hp hs hl (A := truth Q) (by
    rw [sites_truth]
    exact fun _ hx => mem_sdiff.mpr ⟨hj (hq hx),fun hy => disjoint_left.mp hd hy (hq hx)⟩)
  have h₄ := through g σ X hj hq hs hr (A := L.read) (by
    rw [sites_read]
    exact fun _ hx => mem_sdiff.mpr ⟨hi (hl hx),fun hy => disjoint_left.mp hd (hl hx) hy⟩)
  rw [cmi_symm H (truth Q) _ (truth P)] at h₁
  rw [cmi_symm H L.read _ (truth Q),cmi_symm H L.read (truth S ∪ R.read) (truth Q)] at h₂
  rw [cmi_symm H (truth P) _ (truth Q)] at h₃
  have hS : sites (truth S) ⊆ Λ := by rwa [sites_truth]
  rw [← Shell.cmi_eq μ X (L := truth P) (R := truth Q)
    (by rw [sites_truth]; exact hp.trans hi) hS (by rw [sites_truth]; exact hq.trans hj)]
  rw [← Shell.cmi_eq μ X (L := L.read) (R := R.read)
    (by rw [sites_read]; exact hl.trans hi) hS (by rw [sites_read]; exact hr.trans hj)]
  linarith only [h₁,h₂,h₃,h₄]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Condition.Table
end
