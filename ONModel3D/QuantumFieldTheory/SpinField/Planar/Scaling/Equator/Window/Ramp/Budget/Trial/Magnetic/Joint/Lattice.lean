module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Joint.Localized
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick

/-! # Lattice word bound inside a pinned region

The comparison measure and the state being resampled may be different.
Only the comparison measure is required to be a full free state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Joint

open LayerBridge.Surface (InRegion)
open PhaseDiagram
open Signs
open scoped InnerProductSpace

structure Lattice (κ : Channel.State) (T : Finset Site) (A : Finset Tag)
    (m : Tag → ℝ) (B : Tag → Tag → ℝ) : Prop where
  inside : ∀ j ∈ A, j.2.1 ⊆ T
  single : ∀ j ∈ A, |j.2.2| / j.2.1.card *
    (∑ x ∈ j.2.1, ∫ σ, (σ x).val 0 ∂(updateLaw betaChi T XY.aligned).toMeasure) ≤ m j
  pair : ∀ j ∈ A, ∀ k ∈ A, |j.2.2| / j.2.1.card * (|k.2.2| / k.2.1.card) *
    (∑ x ∈ j.2.1, ∑ y ∈ k.2.1, ∫ σ, ⟪(σ x).val, (σ y).val⟫_ℝ ∂κ.toMeasure) ≤ B j k

variable {κ ν : Channel.State} {U J T Q : Finset Site} {A : Finset Tag}
    {m : Tag → ℝ} {B : Tag → Tag → ℝ}

theorem Lattice.word (h : Lattice κ T A m B) (hκ : IsFreeBoundaryState betaChi κ)
    (hB : ∀ i j, B i j = B j i) (hν : InRegion betaChi U ν) (hj : J ⊆ U)
    (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J) (X : ℝ) (p : Sample) :
    WordBound (state ν X U J ∅ ∅ p) A m B := by
  intro ι _ S t k hS
  have hf : Continuous (fun σ => ∏ i ∈ S, leg (t i) (k i) σ) :=
    continuous_finsetProd S fun _ _ => continuous_leg ..
  have hs (σ τ : Channel.Field) (he : ∀ x ∈ T, σ x = τ x) :
      (∏ i ∈ S, leg (t i) (k i) σ) = ∏ i ∈ S, leg (t i) (k i) τ := by
    refine prod_congr rfl fun i hi => ?_
    have hu := h.inside _ (hS i hi)
    exact congrArg (fun u : SpinSpace 2 => u (k i))
      (Relay.reading_congr (fun x hx => he x (hu hx)) (t i).2.2)
  rw [Substitute.plain_mean hν hj ht hn X p hf hs]
  exact Wick.wall hκ h.inside h.single h.pair hB p.1.1 S t k hS

theorem pinned_remainder (ht : T ⊆ U \ J) (hn : neighborhood T \ T ⊆ J)
    (Q : Finset Site) :
    T \ Q ⊆ U \ (J ∪ Q) ∧ neighborhood (T \ Q) \ (T \ Q) ⊆ J ∪ Q := by
  have hm : neighborhood (T \ Q) ⊆ neighborhood T :=
    union_subset_union sdiff_subset (union_subset_union
      (image_mono _ (incident_mono sdiff_subset)) (image_mono _ (incident_mono sdiff_subset)))
  constructor
  · intro i hi
    obtain ⟨hi,hq⟩ := mem_sdiff.mp hi
    obtain ⟨hu,hj⟩ := mem_sdiff.mp (ht hi)
    exact mem_sdiff.mpr ⟨hu,fun h => (mem_union.mp h).elim hj hq⟩
  intro i hi
  obtain ⟨hi,hx⟩ := mem_sdiff.mp hi
  by_cases hq : i ∈ Q
  · exact mem_union_right _ hq
  exact mem_union_left _ (hn (mem_sdiff.mpr
    ⟨hm hi,fun h => hx (mem_sdiff.mpr ⟨h,hq⟩)⟩))

theorem old_white_inside {X : ℝ} {D : Finset White.Tag} (c : Copies X D 1)
    (h : ∀ j ∈ A ∪ c.labels, j.2.1 ⊆ T) : ∀ i ∈ D, i.1 ∈ T := by
  intro i hi
  have hh := h (c.tag (⟨i,hi⟩,0)) (mem_union_right _ (mem_map.mpr ⟨(⟨i,hi⟩,0),mem_univ _,rfl⟩))
  rw [c.support] at hh
  exact hh (mem_singleton_self _)

end Joint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
