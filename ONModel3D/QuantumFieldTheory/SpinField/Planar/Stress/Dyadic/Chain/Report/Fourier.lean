module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.Low
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Chain.Report.High

/-!
# Fourier representation of the Gaussian likelihood

The Fourier variable itself has the standard product Gaussian law.
This keeps the estimate independent of the volume of a frequency box.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain


open MeasureTheory Filter
open scoped Topology
namespace Report

open StatisticalMechanics.FixedCenter.Large.Window (noise)
open StatisticalMechanics.Cylinder.Characteristic (wave wave_add gaussian decay)

variable {I : Type} [Fintype I] {Ω : Type*} [MeasurableSpace Ω]
    {ν : ProbabilityMeasure Ω} {S T : I → Ω → ℝ} {c B R δ : ℝ} {n : ℕ}

def offset (y ξ : I → ℝ) : ℂ := wave (-(∑ i, y i * ξ i))

def evidence (ν : ProbabilityMeasure Ω) (S : I → Ω → ℝ) (y : I → ℝ) :=
  ∫ ω, Posterior.likelihood S y ω ∂ν.toMeasure

omit [MeasurableSpace Ω] in
theorem likelihood_fourier (S : I → Ω → ℝ) (y : I → ℝ) (ω : Ω) :
    (∫ ξ, offset y ξ * wave (phase S ξ ω) ∂noise I) =
      (Posterior.likelihood S y ω : ℂ) := by
  let a := fun i => S i ω - y i
  have he (ξ : I → ℝ) : offset y ξ * wave (phase S ξ ω) = wave (a ⬝ᵥ ξ) := by
    rw [offset, phase, ← wave_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib,
      dotProduct]
    exact congrArg wave (Finset.sum_congr rfl fun i _ => by unfold a; ring)
  simp only [he]
  have hg := gaussian (by norm_num : (0 : ℝ) ≤ 1) a
  rw [Real.toNNReal_one, one_mul] at hg
  refine hg.trans ?_
  have hs : a ⬝ᵥ a = ∑ i, (y i - S i ω) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by unfold a; ring
  rw [hs]
  rfl

theorem transform_integrable (h : ∀ i, Posterior.Controlled ν c B (S i)) (y : I → ℝ) :
    Integrable (fun p : Ω × (I → ℝ) =>
      offset y p.2 * wave (phase S p.2 p.1)) (ν.toMeasure.prod (noise I)) := by
  have hs (i : I) := (h i).measurable
  have hm : Measurable (fun p : Ω × (I → ℝ) =>
      offset y p.2 * wave (phase S p.2 p.1)) := by
    unfold offset phase wave
    fun_prop
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with p
  simp only [offset, norm_mul, wave_one, mul_one, le_refl]

theorem offset_integrable (h : ∀ i, Posterior.Controlled ν c B (S i)) (y : I → ℝ) :
    Integrable (fun ξ => offset y ξ * transform ν S ξ) (noise I) := by
  have hi := (transform_integrable h y).integral_prod_right
  simp only [integral_const_mul] at hi
  exact hi

theorem evidence_fourier (h : ∀ i, Posterior.Controlled ν c B (S i)) (y : I → ℝ) :
    (evidence ν S y : ℂ) = ∫ ξ, offset y ξ * transform ν S ξ ∂noise I := by
  have he := integral_integral_swap (f := fun ω ξ => offset y ξ * wave (phase S ξ ω))
    (transform_integrable h y)
  simp only [likelihood_fourier, integral_const_mul] at he
  exact (integral_ofReal (𝕜 := ℂ) (μ := ν.toMeasure) (f := Posterior.likelihood S y)).symm.trans he

end Report

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain
end
