module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Region

/-! Both endpoints use the same sampled spin configuration. On a
linked event the signs at the two ends agree in the prescribed colour.
The positive window factors can therefore be restored after the graph
comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Delete
open Colour (Leg Placement Linked amplitude contribution word)
open Ring.Lattice (coupling)

variable {Λ : Finset Site} {t b : ℝ} {n : ℕ}

theorem contribution_eq (J : LatticeBond → ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (Λ : Finset Site) (p : Placement t n) (q : Placement 1 n) :
    (∫ ω, contribution (Bond.labels Λ ω) p q ω.1 ∂(Bond.law J μ).toMeasure) =
      (∫ ω, (table Λ ⁻¹' (family Λ p q : Set (Table Λ))).indicator (fun a => ordinary p q a.1)
        ω ∂(Bond.law J μ).toMeasure) / normFactor t n := by
  rw [← integral_div]
  refine integral_congr_ae ((Bond.ae_compatible J μ).mono fun ω h => ?_)
  have he : ω ∈ table Λ ⁻¹' (family Λ p q : Set (Table Λ)) ↔
      Linked (Bond.labels Λ ω) p q := mem_family
  dsimp only
  by_cases hl : Linked (Bond.labels Λ ω) p q
  · rw [contribution, ite_eq_left hl, Set.indicator_of_mem (he.mpr hl)]
    exact ordinary_scale p q ω.1 fun i => h Λ _ _ _ (hl.1 i)
  rw [contribution, ite_eq_right hl, Set.indicator_of_notMem (mt he.mp hl), zero_div]

theorem pairing_eq (J : LatticeBond → ℝ) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (p : Placement t n) (q : Placement 1 n) :
    (∫ ω, word p ω.1 * conj (word q ω.1) ∂(Bond.law J μ).toMeasure).re / 16 =
      (∫ σ, charged p q σ ∂μ.toMeasure) / normFactor t n := by
  have hc : Continuous (fun σ => word p σ * conj (word q σ)) := by
    unfold word phase
    fun_prop
  have hh := integral_map (μ := (Bond.law J μ).toMeasure) measurable_fst.aemeasurable
    hc.aestronglyMeasurable
  rw [Bond.map_spin] at hh
  have he : (∫ σ, word p σ * conj (word q σ) ∂μ.toMeasure).re =
      ∫ σ, (word p σ * conj (word q σ)).re ∂μ.toMeasure :=
    (integral_re (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).symm
  rw [← hh, he,
    ← integral_div, ← integral_div]
  exact integral_congr_ae (.of_forall fun σ => charged_scale p q σ)

/-- Fixed-pair comparison on the finite graph with its two sets of
open bonds. The normalization is valid for any two enclosed windows. -/
theorem finite (K R : ℕ) (hb : 0 ≤ b) (hi : sites t n ⊆ Λ) (ho : sites 1 n ⊆ Λ) :
    Colour.Bound Prod.fst (Bond.law (coupling K R b) (region Λ K R hb)) (Bond.labels Λ) t n := by
  refine ⟨linked_measurable Λ, fun p q => ?_⟩
  rw [contribution_eq, pairing_eq]
  exact div_le_div_of_nonneg_right (unscaled K R hb hi ho p q) (normFactor_nonneg _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
