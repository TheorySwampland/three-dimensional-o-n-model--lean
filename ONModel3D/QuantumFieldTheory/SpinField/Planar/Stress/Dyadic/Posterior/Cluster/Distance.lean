module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Cluster.Split

public import Mathlib.Probability.Kernel.Composition.Prod

/-! Long-range cumulants on the actual noisy sample. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory

namespace Cluster

open Mesh.Grid

variable {Ω U I : Type} [MeasurableSpace Ω] [MeasurableSpace U] [Fintype I]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ} {V : I → Axis → Fin 2 → Ω → ℝ}
    {n : ℕ} {c B : ℝ}

theorem distance_test (κ : Kernel U (Data n)) [IsMarkovKernel κ] (k : Fin n) :
    Gap.Report.Test (fun u => distance (κ u) k) 2 := by
  have hm := Kernel.IsMarkovKernel.map (κ.prod κ) (measurable_splice k)
  simpa only [Kernel.map_apply _ (measurable_splice k), Kernel.prod_apply, distance, separate] using
    Gap.Report.variation_test κ ((κ.prod κ).map (splice k))

theorem mixed_distance (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ k a j, Controlled ν c B (V k a j))
    (y : I × Fin 2 → ℝ) (i : Fin n → I) (b : Fin n → Axis) (k : Fin n) :
    |mixed ν S V y n i b| ≤ cost c B * size y ^ 3 *
      Real.sqrt (distance (joint ν S V y i b) k) := by
  have hs := fun u => (hS u).measurable
  have hv := fun l a j => (hV l a j).measurable
  have hp := joint_probability ν hs hv y i b
  rw [mixed_eq_cumulant ν hs hv]
  exact cumulant_distance hc hB (one_le_size y) (joint_envelope hc hB hS hV le_rfl i b) k

theorem mean_distance (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ k a j, Controlled ν c B (V k a j))
    (i : Fin n → I) (b : Fin n → Axis) (k : Fin n) :
    (∫ p, |mixed ν S V (output S p) n i b| ∂ν.toMeasure.prod (noise I)) ≤
      meanCost c B * dimension I ^ 4 *
        Real.sqrt (∫ p, distance (joint ν S V (output S p) i b) k
          ∂ν.toMeasure.prod (noise I)) := by
  have hs := fun u => (hS u).measurable
  have hv := fun l a j => (hV l a j).measurable
  let κ : Kernel (Ω × (I × Fin 2 → ℝ)) (Data n) :=
    ⟨fun p => joint ν S V (output S p) i b, (measurable_joint ν hs hv i b).comp
      (measurable_output hs)⟩
  have hk : IsMarkovKernel κ := ⟨fun _ => joint_probability ν hs hv _ i b⟩
  have ht := distance_test κ k
  refine average hc hB ((scale_square hc hB hS).mono ?_) ht.1 (ht.integrable _)
    (fun _ => tvDist_nonneg) (.of_forall fun p => mixed_distance hc hB hS hV _ i b k)
  rw [two_mul, add_mul]
  have hd := dimension_pos I
  have hs' := scaleCost_pos hc hB
  exact le_add_of_nonneg_right (by positivity)

end Cluster

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
