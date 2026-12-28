module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Score
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Moment
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Window.Gaussian

/-!
# Two marked reports

In the product of a score and two noisy probes only the two
noise contractions survive. The two reports may use any labels,
and their signal windows may overlap.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain

open QFTInfra.Foundation Matrix

open MeasureTheory ProbabilityTheory Posterior
namespace Detector

variable {I Ω : Type} [Fintype I] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S : I × Fin 2 → Ω → ℝ}
    {V : I → Label → Fin 2 → Ω → ℝ}

local notation "Noise" => (I × Fin 2 → ℝ)

abbrev law (I : Type) [Fintype I] : ProbabilityMeasure (I × Fin 2 → ℝ) :=
  ⟨Grid.noise I, inferInstance⟩

theorem noise_window (u : I × Fin 2) : Window (law I) (fun ξ => ξ u) := by
  refine ⟨measurable_pi_apply u, fun d => ?_⟩
  have hi : Integrable (fun t : ℝ => t ^ d) (gaussianReal 0 1) :=
    integrable_pow_of_mem_interior_integrableExpSet (X := fun x => x)
      (by simp [integrableExpSet_fun_id_gaussianReal]) d
  have hp : MeasurePreserving (fun ξ : Noise => ξ u) (Grid.noise I) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) u
  simp only [← abs_pow]
  exact hp.integrable_comp_of_integrable hi.abs

theorem noise_mean (u : I × Fin 2) :
    (∫ ξ : Noise, ξ u ∂Grid.noise I) = 0 := by
  have hp : MeasurePreserving (fun ξ : Noise => ξ u) (Grid.noise I) (gaussianReal 0 1) :=
    measurePreserving_eval (fun _ : I × Fin 2 => gaussianReal 0 1) u
  have he := integral_map hp.aemeasurable (f := fun x => x) measurable_id.aestronglyMeasurable
  rw [hp.map_eq, integral_id_gaussianReal] at he
  exact he.symm

open StatisticalMechanics.FixedCenter.Large.Window (integral_sq_normal)

open scoped Classical in
theorem noise_pair (u v : I × Fin 2) :
    (∫ ξ : Noise, ξ u * ξ v ∂Grid.noise I) = if u = v then 1 else 0 := by
  let f (i : I × Fin 2) (x : ℝ) :=
    (if i = u then x else 1) * (if i = v then x else 1)
  have he (ξ : Noise) : ∏ i, f i (ξ i) = ξ u * ξ v := by
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [← he]
  rw [Grid.noise, integral_fintype_prod_eq_prod]
  by_cases h : u = v
  · subst v
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun i _ => ?_
    by_cases hu : i = u
    · simp only [f, hu, ↓reduceIte, ← sq, integral_sq_normal]
    simp [f, hu]
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ u) (by simp [f, h])

theorem noise_odd (u v w : I × Fin 2) :
    (∫ ξ : Noise, ξ u * ξ v * ξ w ∂Grid.noise I) = 0 := by
  have hp : MeasurePreserving (fun ξ : Noise => fun i => -ξ i) (Grid.noise I) (Grid.noise I) :=
    measurePreserving_pi (f := fun _ : I × Fin 2 => fun t : ℝ => -t)
      (fun _ => gaussianReal 0 1) (fun _ => gaussianReal 0 1)
      (fun _ => ⟨measurable_id.neg, by rw [gaussianReal_map_neg, neg_zero]⟩)
  have he := integral_map hp.aemeasurable
    (f := fun ξ : Noise => ξ u * ξ v * ξ w)
    (by fun_prop)
  rw [hp.map_eq] at he
  simp only [neg_mul_neg] at he
  simp only [mul_neg, integral_neg] at he
  linarith only [he]

end Detector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
