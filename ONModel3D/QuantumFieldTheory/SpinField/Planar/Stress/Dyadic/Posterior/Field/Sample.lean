module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Trim.Mean

/-! Square integrability of the sampled report before taking the noise average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open Mesh.Grid

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

variable {c B : ℝ}

theorem memLp_sampleMixed_of_twelfth {E : Type} [MeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ] {X : E → (I × Fin 2 → ℝ)}
    (hX : Measurable X) (hi : ∀ u, Integrable (fun t => X t u ^ 12) μ)
    (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    MemLp (fun p : E × Noise => mixed ν S V (X p.1 + p.2) n i b) 2 (μ.prod (noise I)) := by
  have hm : Measurable (fun p : E × Noise => mixed ν S V (X p.1 + p.2) n i b) :=
    (measurable_mixed ν (fun k => (hS k).measurable)
      (fun k a j => (hV k a j).measurable) n i b).comp
      ((hX.comp measurable_fst).add measurable_snd)
  have ht : Integrable (fun t => twelfth (X t)) μ := integrable_finsetSum _ fun u _ => hi u
  have hu := (((integrable_const (1 : ℝ)).add (ht.comp_fst (noise I))).add
    ((noise_integral I).1.comp_snd μ)).const_mul (mixedCost c B ^ 2 * (5 * dimension I) ^ 6)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  exact hu.mono_nonneg (hm.pow_const 2).aestronglyMeasurable (.of_forall fun _ => sq_nonneg _)
    (.of_forall fun p => mixed_sq_noise hc hB hS hV n i b (X p.1) p.2)

theorem memLp_sampleMixed (hc : 0 < c) (hB : 1 ≤ B)
    (hS : ∀ u, Controlled ν c B (S u)) (hV : ∀ i b j, Controlled ν c B (V i b j))
    (n : ℕ) (i : Fin n → I) (b : Fin n → Axis) :
    MemLp (fun p => mixed ν S V (output S p) n i b) 2 (ν.toMeasure.prod (noise I)) := by
  refine memLp_sampleMixed_of_twelfth (X := fun ω u => S u ω)
    (Measurable.of_eval fun u => (hS u).measurable) (fun u => ?_) hc hB hS hV n i b
  simpa only [Even.pow_abs (show Even 12 by decide)] using
    ((hS u).abs_moment hc hB 12).1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
