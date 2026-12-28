module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.Long
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Distance.Image

/-! # Conditional total variation of the actual spin endpoints

Only the retained noisy table is observed. The two spin patterns may
overlap, and the comparison uses no absolute continuity assumption on
their joint law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open StatisticalMechanics.FixedCenter.Five

variable {I : Type} [Fintype I] {S : I × Fin 2 → Observable}

def tv (ν : Grid.Law) (S : I × Fin 2 → Observable) (A B : Finset Site) : ℝ :=
  ∫ p, gap (Heat.post ν.toMeasure (table S) 1 (output S p)) A B
    ∂ν.toMeasure.prod (Grid.noise I)

theorem tv_nonneg (ν : Grid.Law) (S : I × Fin 2 → Observable) (A B : Finset Site) :
    0 ≤ tv ν S A B := integral_nonneg fun _ => tvDist_nonneg

theorem gap_kernel {U : Type} [MeasurableSpace U]
    (κ : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ] (A B : Finset Site) :
    Gap.Report.Test (fun u => gap (κ u) A B) 2 := by
  simpa only [linked_apply,apart_apply,gap] using
    Gap.Report.variation_test (linked κ A B) (apart κ A B)

theorem gap_swap {U : Type} [MeasurableSpace U]
    (κ : Kernel U (SpinConfiguration 2)) [IsMarkovKernel κ] (A B : Finset Site) (u : U) :
    gap (κ u) B A ≤ gap (κ u) A B := by
  have h := tvDist_map_le (linked κ A B u) (apart κ A B u) measurable_swap
  rw [← Kernel.map_apply _ measurable_swap,← Kernel.map_apply _ measurable_swap,
    linked_swap,apart_swap,linked_apply,apart_apply,linked_apply,apart_apply] at h
  exact h

theorem tv_symm (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) (A B : Finset Site) :
    tv ν S A B = tv ν S B A := by
  unfold tv
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  exact le_antisymm (gap_swap (base ν hS) B A p) (gap_swap (base ν hS) A B p)

theorem tv_le_two (ν : Grid.Law) (hS : ∀ u, Measurable (S u)) (A B : Finset Site) :
    tv ν S A B ≤ 2 :=
  (le_abs_self _).trans
    ((gap_kernel (base ν hS) A B).mean (ν.toMeasure.prod (Grid.noise I)))

theorem tuple_le_tv (ν : Grid.Law) (hS : ∀ u, Measurable (S u))
    {V : I → Axis → Fin 2 → Observable} (hV : ∀ i b j, Measurable (V i b j))
    {n : ℕ} (i : Fin n → I) (b : Fin n → Axis) (k : Fin n) {A B : Finset Site}
    (ha : DependsOn (record S V (i k) (b k)) (A : Set Site))
    (hb : ∀ l ≠ k, DependsOn (record S V (i l) (b l)) (B : Set Site)) :
    (∫ p, Cluster.distance (Cluster.joint ν S V (output S p) i b) k
      ∂ν.toMeasure.prod (Grid.noise I)) ≤ tv ν S A B :=
  integral_mono_of_nonneg (.of_forall fun _ => tvDist_nonneg)
    ((gap_kernel (base ν hS) A B).integrable _)
    (.of_forall fun p => cluster_distance ν hS hV i b (output S p) ha hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Endpoint
end
