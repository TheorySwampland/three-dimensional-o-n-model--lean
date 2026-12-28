module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Measurable

/-! Every Gaussian score has zero mean when the hidden configurations
and the posterior use the same prior. This includes a fixed Gibbs
boundary and does not require derivatives of a conditional law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory ProbabilityTheory
open scoped Topology

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Axis → Fin 2 → Ω → ℝ} {i : I} {b : Axis}

local notation "Noise" => (I × Fin 2 → ℝ)

/-- Evaluate the posterior score on the actual noisy table. -/
def sampledScore (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Axis → Fin 2 → Ω → ℝ) (i : I) (b : Axis) (p : Ω × Noise) : ℝ :=
  let y := fun u => S u p.1 + p.2 u
  posterior ν S y (score S V y i b)

/-- The table is finite. Its unit variance noises are integrated out
at a fixed configuration before applying a Gibbs update. -/
def noiseScore (ν : ProbabilityMeasure Ω) (S : I × Fin 2 → Ω → ℝ)
    (V : I → Axis → Fin 2 → Ω → ℝ) (i : I) (b : Axis) (σ : Ω) : ℝ :=
  ∫ ξ, sampledScore ν S V i b (σ, ξ) ∂Mesh.Grid.noise I

theorem raw_score (hi : ∀ j, Integrable (V i b j) ν.toMeasure) :
    let F := fun p : Ω × Noise => score S V (fun u => S u p.1 + p.2 u) i b p.1
    Integrable F (ν.toMeasure.prod (Mesh.Grid.noise I)) ∧
    (∫ p, F p ∂ν.toMeasure.prod (Mesh.Grid.noise I)) = 0 := by
  have hξ (u : I × Fin 2) : Integrable (fun ξ : Noise => ξ u) (Mesh.Grid.noise I) :=
    (StatisticalMechanics.FixedCenter.Five.Heat.integrable_noise (I × Fin 2)).eval u
  have he (u : I × Fin 2) : (∫ ξ, ξ u ∂Mesh.Grid.noise I) = 0 := by
    have hp : MeasurePreserving (fun ξ : Noise => ξ u) (Mesh.Grid.noise I) (gaussianReal 0 1) :=
      measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) u
    have h := integral_map hp.aemeasurable (f := fun x => x) measurable_id.aestronglyMeasurable
    rw [hp.map_eq, integral_id_gaussianReal] at h
    exact h.symm
  have hh (j : Fin 2) : Integrable (fun p : Ω × Noise => V i b j p.1 * p.2 (i,j))
      (ν.toMeasure.prod (Mesh.Grid.noise I)) :=
    (hi j).mul_prod (hξ (i,j))
  simp only [score, add_sub_cancel_left, mul_comm _ (V i b _ _)]
  refine ⟨integrable_finsetSum _ fun j _ => hh j, ?_⟩
  rw [integral_finsetSum _ fun j _ => hh j]
  exact Finset.sum_eq_zero fun j _ => by
    rw [integral_prod_mul (V i b j) (fun ξ : Noise => ξ (i,j)), he, mul_zero]

theorem sampledScore_zero
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hi : ∀ j, Integrable (V i b j) ν.toMeasure) :
    Integrable (sampledScore ν S V i b) (ν.toMeasure.prod (Mesh.Grid.noise I)) ∧
    (∫ p, sampledScore ν S V i b p ∂ν.toMeasure.prod (Mesh.Grid.noise I)) = 0 := by
  let f := fun p : Ω × Noise => score S V p.2 i b p.1
  let Y := fun y => posterior ν S y (score S V y i b)
  have hf : Measurable f := (measurable_score_with
    (S := fun _ => S) (V := fun _ => V) (y := id)
    (fun k => (hS k).comp measurable_snd) (fun k a j => (hV k a j).comp measurable_snd)
    measurable_pi_apply i b).comp measurable_swap
  obtain ⟨hJ, he⟩ := raw_score (S := S) hi
  have hJ' : Integrable (fun p =>
      f (p.1, StatisticalMechanics.FixedCenter.Five.Heat.read (table S) 1 p))
      (ν.toMeasure.prod (StatisticalMechanics.FixedCenter.Five.Heat.noise (I × Fin 2))) := by
    simp only [read_one]
    exact hJ
  have hY : Integrable Y (volume.withDensity (fun y => ENNReal.ofReal (marginal ν S y))) := by
    have hj := StatisticalMechanics.FixedCenter.Five.Heat.integrable_integral_post
      (measurable_table hS) one_pos hf hJ'
    simp only [Y, posterior_eq_integral ν hS]
    rw [marginal_eq_density, ← StatisticalMechanics.FixedCenter.Five.Heat.observed_density _
      (measurable_table hS) one_pos]
    exact hj
  have hp := observed ν hS
  refine ⟨hp.integrable_comp_of_integrable hY, ?_⟩
  have hm := integral_map hp.aemeasurable (f := Y) (by
    rw [hp.map_eq]
    exact hY.aestronglyMeasurable)
  rw [hp.map_eq] at hm
  exact hm.symm.trans ((bayes ν hS hf hJ).symm.trans he)

theorem noiseScore_zero
    (hS : ∀ u, Measurable (S u)) (hV : ∀ i b j, Measurable (V i b j))
    (hi : ∀ j, Integrable (V i b j) ν.toMeasure) :
    Integrable (noiseScore ν S V i b) ν.toMeasure ∧
    (∫ σ, noiseScore ν S V i b σ ∂ν.toMeasure) = 0 := by
  obtain ⟨hj, he⟩ := sampledScore_zero hS hV hi
  exact ⟨hj.integral_prod_left, (integral_prod _ hj).symm.trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
