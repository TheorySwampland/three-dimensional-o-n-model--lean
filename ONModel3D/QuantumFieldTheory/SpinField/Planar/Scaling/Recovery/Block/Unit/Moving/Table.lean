module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Unit.Moving
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.One
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance

/-! One magnetic table for two moving rectangular observations.
The observations can change independently as long as their limiting
closures are disjoint. The one-sided result needs only a uniform
physical gap to the other spin set. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit

open Critical NonGaussian Filter QFTInfra.Foundation MeasureTheory Scaling
open Cell (information)
open Block.Compact (Joint Moment)
open Variation (project table)
open Distance (One Gap sample)
open scoped Topology

local notation "Ω" => SpinConfiguration 2
variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily}
    {z : Spacing → Spacing} {a : ℕ → Spacing} {μ : FieldLaw 2} {b c : ℕ → Cut}
    {D E : Set (Point 2)} {A A' B : ℕ → Set Site} {δ : ℝ}

theorem transport_one (he : A =ᶠ[atTop] A') (h : One A' B ν S z a b) :
    One A B ν S z a b := by
  intro d hd
  filter_upwards [h d hd] with j hj
  filter_upwards [hj,he] with i hi hi'
  exact hi'.symm ▸ hi

variable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (h : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    (hA : Moving D a A) (hb : Generates D μ b)

include hν hS ha h hμ hA hb

theorem Moving.one (hδ : 0 < δ)
    (hg : ∀ᶠ i in atTop, ∀ x ∈ A i, ∀ y ∈ B i, δ ≤ (a i).val * ‖x-y‖) :
    One A B ν S z a b := by
  have ho := hA.rectangular.open_set
  obtain ⟨u,v,e,hw,hu,hv,⟨rfl,he⟩|⟨rfl,he⟩⟩ := hA
  · refine transport_one he (Distance.inner hν hS ha h hμ ho hb hw hu hv hδ
      Set.inter_subset_left (Set.Subset.refl _) ?_)
    filter_upwards [hg,he] with i hi hi'
    exact hi' ▸ hi
  refine transport_one he (Distance.outer hν hS ha h hμ ho hb hw hu hv hδ
    Set.inter_subset_left (Set.Subset.refl _) ?_)
  filter_upwards [hg,he] with i hi hi'
  exact hi' ▸ hi

theorem Moving.prediction (hB : Near E a B) (hd : Disjoint (closure D) (closure E)) :
    One A B ν S z a b := by
  obtain ⟨δ,hδ,hg⟩ := hA.separated hB hd
  exact hA.one hν hS ha h hμ hb hδ hg

theorem Moving.projected (hB : Near E a B) (hd : Disjoint (closure D) (closure E)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ → Ω × Ω → ℝ,
      (∀ᶠ i in atTop, Joint ν.toMeasure (information (A i))
        (information (B i)) (K i) ∧ Moment ν.toMeasure (K i) C) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
        (∫ q, |K i q - project ν.toMeasure (sample S z a b j i) (K i) q|
          ∂ν.toMeasure.prod ν.toMeasure) < ε := by
  have hg := hA.gap ha hB hd
  obtain ⟨C,hC,K,hK⟩ := hg.densities hν
  exact ⟨C,hC,K,hK,Distance.estimate hν hS hg (hK.mono fun _ hi => hi.1)
    (hA.prediction hν hS ha h hμ hb hB hd)⟩

theorem Moving.tables (hB : Moving E a B) (hc : Generates E μ c)
    (hd : Disjoint (closure D) (closure E)) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℕ → Ω × Ω → ℝ,
      (∀ᶠ i in atTop, Joint ν.toMeasure (information (A i))
        (information (B i)) (K i) ∧ Moment ν.toMeasure (K i) C) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ i in atTop,
        (∫ q, |K i q - table ν.toMeasure (sample S z a b j i) (sample S z a c j i) q|
          ∂ν.toMeasure.prod ν.toMeasure) < ε := by
  have hg := hA.gap ha hB.near hd
  obtain ⟨C,hC,K,hK⟩ := hg.densities hν
  exact ⟨C,hC,K,hK,Distance.paired hν hS hg (hK.mono fun _ hi => hi.1)
    (hA.prediction hν hS ha h hμ hb hB.near hd)
    (hB.prediction hν hS ha h hμ hc hA.near hd.symm) hb hc hA.contains hB.contains⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Unit
