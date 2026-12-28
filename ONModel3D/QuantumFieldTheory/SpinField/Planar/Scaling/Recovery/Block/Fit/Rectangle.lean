module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Separated
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance

/-! A magnetic record on a rectangle or on its full exterior predicts
the remote observation. The joint density can be averaged on this
one record while the entire other spin set is kept fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance

open Critical NonGaussian Filter QFTInfra.Foundation MeasureTheory Scaling
open Cell (information)
open Block.Compact (Joint Moment)
open Variation (project table)
open Block.Unit (Rectangular)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2} {b c : ℕ → Cut}
    {D E : Set (Point 2)} {B : ℕ → Set Site} {δ : ℝ}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hD : Rectangular D) (hb : Generates D μ b)

include hν hS ha h hμ hD hb

theorem rectangle (hδ : 0 < δ)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ location (a i) ⁻¹' D, ∀ y ∈ B i,
      δ ≤ (a i).val * ‖x-y‖) :
    One (fun i => location (a i) ⁻¹' D) B ν S z a b ∧
      Gap (fun i => location (a i) ⁻¹' D) B := by
  have ho := hD.open_set
  obtain ⟨u,v,hw,rfl|rfl⟩ := hD
  · obtain ⟨e,hu,hv,he⟩ := Unit.inside ha u v
    simp only [he] at hg ⊢
    exact ⟨inner hν hS ha h hμ ho hb hw hu hv hδ Set.inter_subset_left
      (Set.Subset.refl _) hg,Unit.gap_inner ha hw hu hv hδ hg⟩
  obtain ⟨e,hu,hv,he⟩ := Unit.outside ha u v
  simp only [he] at hg ⊢
  exact ⟨outer hν hS ha h hμ ho hb hw hu hv hδ Set.inter_subset_left
    (Set.Subset.refl _) hg,Unit.gap_outer ha hw hu hv hδ hg⟩

theorem separated (hd : Disjoint (closure D) (closure E)) :
    One (fun i => location (a i) ⁻¹' D) (fun i => location (a i) ⁻¹' E) ν S z a b := by
  obtain ⟨δ,hδ,hg⟩ := hD.separated hd
  exact (rectangle hν hS ha h hμ hD hb hδ
    (.of_forall fun i => Unit.physical hg (a i))).1

theorem projected (hd : Disjoint (closure D) (closure E)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ → Ω × Ω → ℝ,
      (∀ᶠ i in atTop, Joint ν.toMeasure (information (location (a i) ⁻¹' D))
        (information (location (a i) ⁻¹' E)) (K i) ∧ Moment ν.toMeasure (K i) C) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
        (∫ q, |K i q - project ν.toMeasure (sample S z a b j i) (K i) q|
          ∂ν.toMeasure.prod ν.toMeasure) < ε := by
  have hg := hD.gap ha hd
  obtain ⟨C,hC,K,hK⟩ := hg.densities hν
  exact ⟨C,hC,K,hK,estimate hν hS hg (hK.mono fun _ hi => hi.1)
    (separated hν hS ha h hμ hD hb hd)⟩

theorem tables (hE : Rectangular E) (hc : Generates E μ c)
    (hd : Disjoint (closure D) (closure E)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ → Ω × Ω → ℝ,
      (∀ᶠ i in atTop, Joint ν.toMeasure (information (location (a i) ⁻¹' D))
        (information (location (a i) ⁻¹' E)) (K i) ∧ Moment ν.toMeasure (K i) C) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
        (∫ q, |K i q - table ν.toMeasure (sample S z a b j i) (sample S z a c j i) q|
          ∂ν.toMeasure.prod ν.toMeasure) < ε := by
  have hg := hD.gap ha hd
  obtain ⟨C,hC,K,hK⟩ := hg.densities hν
  refine ⟨C,hC,K,hK,paired hν hS hg (hK.mono fun _ hi => hi.1)
    (separated hν hS ha h hμ hD hb hd)
    (separated hν hS ha h hμ hE hc hd.symm) hb hc ?_ ?_⟩
  · exact fun _ hf => .of_forall fun _ => Set.preimage_mono hf.2
  exact fun _ hf => .of_forall fun _ => Set.preimage_mono hf.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Distance
end
