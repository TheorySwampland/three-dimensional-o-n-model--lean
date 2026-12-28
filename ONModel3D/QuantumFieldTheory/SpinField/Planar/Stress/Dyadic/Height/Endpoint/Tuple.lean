module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Law

/-! # Projection to a joint tuple of records

A single finite endpoint suffices for any tuple of signal and velocity
records that it determines. Repeated rows and repeated axes are allowed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Posterior.Cluster

variable {U I : Type} [MeasurableSpace U] [Fintype I]
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}
    {n : ℕ}

omit [Fintype I] in
theorem tuple_depends {B : Finset Site} {i : Fin n → I} {b : Fin n → Axis}
    (hs : ∀ k c, DependsOn (S (i k,c)) (B : Set Site))
    (hv : ∀ k c, DependsOn (V (i k) (b k) c) (B : Set Site)) :
    DependsOn (tuple S V i b) (B : Set Site) := by
  intro σ τ he
  exact funext fun k => record_depends (hs k) (hv k) he

omit [Fintype I] in
theorem tuple_project (ρ : Measure U) [IsFiniteMeasure ρ]
    (κ η : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ] [IsMarkovKernel η]
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    {B : Finset Site} (i : Fin n → I) (b : Fin n → Axis)
    (hs : ∀ k c, DependsOn (S (i k,c)) (B : Set Site))
    (hv : ∀ k c, DependsOn (V (i k) (b k) c) (B : Set Site)) :
    klDiv (ρ ⊗ₘ κ.map (tuple S V i b)) (ρ ⊗ₘ η.map (tuple S V i b)) ≤ information ρ κ η B :=
  project ρ κ η (measurable_tuple hS hV i b) (tuple_depends hs hv)

theorem tuple_law {P : U → Grid.Law} (κ : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ]
    (hκ : ∀ u, κ u = (P u).toMeasure)
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (i : Fin n → I) (b : Fin n → Axis) {q : U → Source I} (hq : Measurable q) (u : U) :
    (posteriorKernel κ hκ hS hq).map (tuple S V i b) u =
      joint (P u) S V (output S (q u)) i b := by
  rw [Kernel.map_apply _ (measurable_tuple hS hV i b)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
