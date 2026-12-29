module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Pressure.Thermal.Matrix
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Slab.Angular.Product

/-! Canonical angular sums converge to the Haar partition of any fixed finite
network, including a network whose bonds have been reassigned along a seam. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Scaling.Equator.Loop.Time.Light.Slab
open scoped Classical Topology

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Network V E)

def canonicalPartition (n : ℕ) (A : Finset E) : ℝ :=
  (Fintype.card (V → Angular.Bits n) : ℝ)⁻¹ *
    ∑ u : V → Angular.Bits n, G.weight A (XY.points V (Angular.canonical n ∘ u))

theorem canonicalPartition_tendsto (A : Finset E) :
    Tendsto (fun n => G.canonicalPartition n A) atTop (𝓝 (G.partition A)) := by
  let W (η : V → Spin 2) := G.weight A (XY.points V η)
  have hc : Continuous W := (G.continuous_weight A).comp (XY.points V).continuous
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have ht (η : V → Spin 2) :
      Tendsto (fun n => W (Angular.canonical n ∘ Angular.record n η)) atTop (𝓝 (W η)) :=
    (hc.tendsto η).comp (tendsto_pi_nhds.mpr fun x => Angular.canonical_tendsto (η x))
  have h := Angular.record_limit (T := V) (fun n u => W (Angular.canonical n ∘ u))
    (f := W) (C := M) (fun _ _ => hM _ (Set.mem_univ _)) (.of_forall ht)
  have he := (XY.points_preserving V).integral_comp (XY.points V).measurableEmbedding (G.weight A)
  change (∫ η, W η ∂spinProduct 2 V) = G.partition A at he
  rw [he] at h
  simpa only [canonicalPartition,smul_eq_mul,W] using h

theorem log_canonicalPartition_tendsto (A : Finset E) :
    Tendsto (fun n => Real.log (G.canonicalPartition n A)) atTop (𝓝 (G.value A)) :=
  (Real.continuousAt_log (G.partition_pos A).ne').tendsto.comp (G.canonicalPartition_tendsto A)

end Network

namespace Matrix

variable {X : Type} [Fintype X] [DecidableEq X]

theorem Z_eq_canonicalPartition (n : ℕ) (L : ℕ+) (f g : X → X) :
    Z n L f g = (network L f g).canonicalPartition n Finset.univ := by
  rw [Z_eq_graph_average]
  unfold Network.canonicalPartition
  congr 1
  · exact congrArg (fun h : Fintype (Vertex L X → Angular.Bits n) =>
      ((@Fintype.card _ h : ℝ)⁻¹)) (Subsingleton.elim _ _)
  · exact congrArg (fun h : Fintype (Vertex L X → Angular.Bits n) =>
      ∑ u ∈ @Finset.univ _ h, (network L f g).weight Finset.univ
        (XY.points (Vertex L X) (Angular.canonical n ∘ u))) (Subsingleton.elim _ _)

end Matrix

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Pressure.Thermal
end
