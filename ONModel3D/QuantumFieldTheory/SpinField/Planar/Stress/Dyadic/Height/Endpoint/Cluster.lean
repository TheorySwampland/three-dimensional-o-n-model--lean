module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Tuple
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Channel

/-! # Independence comparison for a long edge of a tuple

At one end the observation records only the selected coordinate. All
other coordinates may depend jointly on the opposite endpoint. Both
endpoints retain the full spin patterns on the specified windows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Posterior.Cluster
open StatisticalMechanics.FixedCenter.Five

variable {I : Type} [Fintype I] {n : ℕ}
    {S : I × Fin 2 → Observable} {V : I → Axis → Fin 2 → Observable}

def jointSpins (P : Measure (SpinConfiguration 2)) (A B : Finset Site) :=
  P.map fun σ => (read A σ,read B σ)

def separateSpins (P : Measure (SpinConfiguration 2)) (A B : Finset Site) :=
  (P.map (read A)).prod (P.map (read B))

def gap (P : Measure (SpinConfiguration 2)) (A B : Finset Site) : ℝ :=
  tvDist (jointSpins P A B) (separateSpins P A B)

theorem tuple_distance (P : Measure (SpinConfiguration 2)) [IsProbabilityMeasure P]
    {X : SpinConfiguration 2 → Data n} (hm : Measurable X) {k : Fin n} {A B : Finset Site}
    (ha : DependsOn (fun σ => X σ k) (A : Set Site))
    (hb : ∀ l ≠ k, DependsOn (fun σ => X σ l) (B : Set Site)) :
    distance (P.map X) k ≤ gap P A B :=
  distance_le (X := X) (P := P) (k := k) (continuous_read A).measurable
    (continuous_read B).measurable (factors ((measurable_pi_apply k).comp hm) ha)
    (fun l h => factors ((measurable_pi_apply l).comp hm) (hb l h))

theorem cluster_distance (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    (hV : ∀ i b j, Measurable (V i b j))
    (i : Fin n → I) (b : Fin n → Axis) (y : I × Fin 2 → ℝ) {k : Fin n} {A B : Finset Site}
    (ha : DependsOn (record S V (i k) (b k)) (A : Set Site))
    (hb : ∀ l ≠ k, DependsOn (record S V (i l) (b l)) (B : Set Site)) :
    distance (joint ν S V y i b) k ≤ gap (Heat.post ν.toMeasure (table S) 1 y) A B := by
  have := Heat.probability_post ν.toMeasure (measurable_table hS) one_pos y
  exact tuple_distance _ (measurable_tuple hS hV i b) ha hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
