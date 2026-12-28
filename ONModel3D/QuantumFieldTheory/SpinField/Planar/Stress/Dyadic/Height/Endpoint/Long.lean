module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Information
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Average

/-! # Averaging the long-edge comparison

The information is the relative entropy of the conditional joint spin
law against the conditional product law, with source variables retained.
Either end of a long edge can carry the singled-out coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Posterior.Cluster

variable {I : Type} [Fintype I] {n : ℕ}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}

def spinInformation (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (A B : Finset Site) : ℝ≥0∞ :=
  let ρ := ν.toMeasure.prod (Grid.noise I)
  klDiv (ρ ⊗ₘ linked (base ν hS) A B) (ρ ⊗ₘ apart (base ν hS) A B)

theorem spinInformation_symm (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (A B : Finset Site) :
    spinInformation ν hS A B = spinInformation ν hS B A :=
  le_antisymm (swap_le (base ν hS) (ν.toMeasure.prod (Grid.noise I)) B A)
    (swap_le (base ν hS) (ν.toMeasure.prod (Grid.noise I)) A B)

theorem distance_le_of_information (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : Fin n → I) (b : Fin n → Axis)
    (k : Fin n) {A B : Finset Site}
    (ha : DependsOn (record S V (i k) (b k)) (A : Set Site))
    (hb : ∀ l ≠ k, DependsOn (record S V (i l) (b l)) (B : Set Site))
    {d : ℝ} (hd : 0 ≤ d) (h : spinInformation ν hS A B ≤ ENNReal.ofReal (d^2 / 2)) :
    (∫ p, distance (joint ν S V (output S p) i b) k ∂ν.toMeasure.prod (Grid.noise I)) ≤ d := by
  let ρ := ν.toMeasure.prod (Grid.noise I)
  let κ := base ν hS
  have ht := Gap.Report.variation_test (linked κ A B) (apart κ A B)
  have hh : InformationTheory.klDiv (ρ ⊗ₘ linked κ A B) (ρ ⊗ₘ apart κ A B) ≤
      ENNReal.ofReal (d^2 / 2) := h
  refine (integral_mono_of_nonneg (.of_forall fun _ => tvDist_nonneg)
    (ht.integrable ρ) ?_).trans (conditional_variation_le hd hh)
  refine Filter.Eventually.of_forall fun p => ?_
  change distance (joint ν S V (output S p) i b) k ≤ tvDist (linked κ A B p) (apart κ A B p)
  rw [linked_apply,apart_apply]
  exact cluster_distance ν hS hV i b (output S p) ha hb

theorem distance_squared (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : Fin n → I) (b : Fin n → Axis)
    (k : Fin n) {A B : Finset Site}
    (ha : DependsOn (record S V (i k) (b k)) (A : Set Site))
    (hb : ∀ l ≠ k, DependsOn (record S V (i l) (b l)) (B : Set Site)) :
    ENNReal.ofReal ((∫ p, distance (joint ν S V (output S p) i b) k ∂ν.toMeasure.prod (Grid.noise I))^2) ≤
      2 * spinInformation ν hS A B :=
  Distance.square_le (integral_nonneg fun _ => tvDist_nonneg)
    (fun _ => distance_le_of_information ν hS hV i b k ha hb)

theorem distance_mean (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j)) (i : Fin n → I) (b : Fin n → Axis)
    (k : Fin n) {A B : Finset Site}
    (ha : DependsOn (record S V (i k) (b k)) (A : Set Site))
    (hb : ∀ l ≠ k, DependsOn (record S V (i l) (b l)) (B : Set Site))
    {d : ℝ} (hd : 0 ≤ d) (h : 2 * spinInformation ν hS A B ≤ ENNReal.ofReal (d^2)) :
    (∫ p, distance (joint ν S V (output S p) i b) k ∂ν.toMeasure.prod (Grid.noise I)) ≤ d :=
  Distance.mean_le hd ((distance_squared ν hS hV i b k ha hb).trans h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
