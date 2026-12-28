module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Test

/-! A perturbation of the private letter likelihood changes the
central spin posterior by at most twice the integrated discrepancy
after weighting by the true word probability. No uniform lower
bound on the probability of a word is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change

open MeasureTheory ProbabilityTheory StatisticalMechanics
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Posterior
open Gap.Report (Test)
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
local notation "Ω" => SpinConfiguration 2

variable {I : Type} [Fintype I] {S T : I × Fin 2 → Observable}

def price (D : Finset Site) (S T : I × Fin 2 → Observable) (ν : ProbabilityMeasure Ω) :=
  tvDist (image ν S 0 (read D)) (image ν T 0 (read D))

theorem price_test (D : Finset Site) (hS : ∀ u, Measurable (S u))
    (hT : ∀ u, Measurable (T u)) {E : Type} [MeasurableSpace E] {P : E → ProbabilityMeasure Ω}
    (κ : Kernel E Ω) [IsMarkovKernel κ] (hκ : ∀ σ, κ σ = (P σ).toMeasure) :
    Test (fun σ => price D S T (P σ)) 2 := by
  let K (R : I × Fin 2 → Observable) (hR : ∀ i, Measurable (R i)) : Kernel E (Pattern 2 D) :=
    ⟨fun σ => image (P σ) R 0 (read D),
      measurable_image κ hκ hR (y := fun _ => 0) measurable_const
        (F := fun _ => read D) ((continuous_read _).measurable.comp measurable_snd)⟩
  have : IsMarkovKernel (K S hS) :=
    ⟨fun σ => image_probability (P σ) hS 0 (continuous_read _).measurable⟩
  have : IsMarkovKernel (K T hT) :=
    ⟨fun σ => image_probability (P σ) hT 0 (continuous_read _).measurable⟩
  exact Gap.Report.variation_test (K S hS) (K T hT)

theorem weight_test (hS : ∀ u, Measurable (S u)) : Test (likelihood S 0) 1 :=
  ⟨measurable_likelihood hS _,fun σ => (abs_of_pos (likelihood_pos S 0 σ)).trans_le
    (likelihood_le_one S 0 σ)⟩

private theorem weighted (ν : ProbabilityMeasure Ω) (D : Finset Site)
    (hS : ∀ u, Measurable (S u)) {f : Pattern 2 D → ℝ} (hf : Measurable f) :
    (∫ σ, likelihood S 0 σ ∂ν.toMeasure) * (∫ u, f u ∂image ν S 0 (read D)) =
      ∫ σ, f (read D σ) * likelihood S 0 σ ∂ν.toMeasure := by
  rw [image,integral_map_of_stronglyMeasurable (continuous_read D).measurable
    hf.stronglyMeasurable,← posterior_eq_integral ν hS,Posterior.posterior]
  exact mul_div_cancel₀ _ (evidence_pos ν hS 0).ne'

theorem price_le (ν : ProbabilityMeasure Ω) (D : Finset Site)
    (hS : ∀ u, Measurable (S u)) (hT : ∀ u, Measurable (T u)) :
    (∫ σ, likelihood S 0 σ ∂ν.toMeasure) * price D S T ν ≤
      2 * ∫ σ, |likelihood S 0 σ - likelihood T 0 σ| ∂ν.toMeasure := by
  let K := Kernel.const Unit (image ν S 0 (read D))
  let H := Kernel.const Unit (image ν T 0 (read D))
  have : IsProbabilityMeasure (image ν S 0 (read D)) :=
    image_probability ν hS 0 (continuous_read _).measurable
  have : IsProbabilityMeasure (image ν T 0 (read D)) :=
    image_probability ν hT 0 (continuous_read _).measurable
  have : IsMarkovKernel K := by unfold K; infer_instance
  have : IsMarkovKernel H := by unfold H; infer_instance
  let f := Height.Variation.sign K H ()
  let a := ∫ u, f u ∂image ν T 0 (read D)
  have hf : Test f 1 := (Height.Variation.sign_test K H).comp measurable_prodMk_left
  have ha : |a| ≤ 1 := hf.mean _
  have he : price D S T ν = (∫ u, f u ∂image ν S 0 (read D)) - a :=
    Height.Variation.sign_eq K H ()
  let g := fun u => f u - a
  have hg : Test g 2 := ⟨hf.1.sub measurable_const,fun u =>
    (abs_sub _ _).trans ((add_le_add (hf.2 u) ha).trans_eq one_add_one_eq_two)⟩
  have hmean (ρ : Measure (Pattern 2 D)) [IsProbabilityMeasure ρ] :
      (∫ u, g u ∂ρ) = (∫ u, f u ∂ρ) - a := by
    rw [show g = fun u => f u - a from rfl,integral_sub (hf.integrable _) (integrable_const _)]
    simp
  have hs := weighted ν D hS hg.1
  have ht := weighted ν D hT hg.1
  rw [hmean,← he] at hs
  rw [hmean,show (∫ u, f u ∂image ν T 0 (read D)) = a from rfl,sub_self,mul_zero] at ht
  have hi : Test (fun σ => g (read D σ)) 2 := hg.comp (continuous_read D).measurable
  rw [hs,← sub_zero (∫ σ, g (read D σ) * likelihood S 0 σ ∂ν.toMeasure),ht,
    ← integral_sub ((hi.mul (weight_test hS)).integrable ν.toMeasure)
      ((hi.mul (weight_test hT)).integrable ν.toMeasure),← integral_const_mul]
  refine integral_mono ((((hi.mul (weight_test hS)).integrable ν.toMeasure).sub
    ((hi.mul (weight_test hT)).integrable ν.toMeasure)))
    ((((weight_test hS).integrable ν.toMeasure).sub
      ((weight_test hT).integrable ν.toMeasure)).abs.const_mul _) fun σ => ?_
  change g _ * _ - g _ * _ ≤ 2 * |likelihood S 0 σ - likelihood T 0 σ|
  rw [← mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hg.2 _) (abs_nonneg _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Change
end
