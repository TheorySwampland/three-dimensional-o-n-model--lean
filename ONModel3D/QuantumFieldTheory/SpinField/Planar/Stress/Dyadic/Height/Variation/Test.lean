module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV

/-! # A measurable optimal test for a pair of kernels

Using the sum as a common reference measure allows singular components
on either side. The sign of the difference of the two conditional
densities attains the total variation in every fiber. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {U E : Type} [MeasurableSpace U] [MeasurableSpace E]
    [MeasurableSpace.CountableOrCountablyGenerated U E]
    (κ η : Kernel U E) [IsFiniteKernel κ] [IsFiniteKernel η]

private theorem density (u : U) (h : κ u ≪ η u) :
    (η u).withDensity (κ.rnDeriv η u) = κ u :=
  (withDensity_congr_ae (Kernel.rnDeriv_eq_rnDeriv_measure
    (κ := κ) (η := η) (a := u))).trans (Measure.withDensity_rnDeriv_eq _ _ h)

def lower (u : U) : Set E :=
  {x | κ.rnDeriv (κ + η) u x ≤ η.rnDeriv (κ + η) u x}

omit [IsFiniteKernel κ] [IsFiniteKernel η] in
theorem lower_measurable : MeasurableSet {p : U × E | p.2 ∈ lower κ η p.1} :=
  measurableSet_le (κ.measurable_rnDeriv (κ + η)) (η.measurable_rnDeriv (κ + η))

theorem hahn (u : U) : IsHahnDecomposition (κ u) (η u) (lower κ η u) := by
  have hm : MeasurableSet (lower κ η u) := (lower_measurable κ η).preimage measurable_prodMk_left
  have hk : κ u ≪ (κ + η) u := Measure.absolutelyContinuous_of_le
    (by rw [add_apply]; exact le_add_of_nonneg_right bot_le)
  have he : η u ≪ (κ + η) u := Measure.absolutelyContinuous_of_le
    (by rw [add_apply]; exact le_add_of_nonneg_left bot_le)
  refine ⟨hm,?_,?_⟩
  · rw [← density κ (κ + η) u hk,← density η (κ + η) u he,restrict_withDensity hm,
      restrict_withDensity hm]
    exact withDensity_mono (ae_restrict_of_forall_mem hm fun _ hx => hx)
  · rw [← density κ (κ + η) u hk,← density η (κ + η) u he,restrict_withDensity hm.compl,
      restrict_withDensity hm.compl]
    exact withDensity_mono (ae_restrict_of_forall_mem hm.compl fun _ hx => le_of_not_ge hx)

open scoped Classical in
def sign (u : U) (x : E) : ℝ := if x ∈ lower κ η u then -1 else 1

omit [IsFiniteKernel κ] [IsFiniteKernel η] in
theorem sign_test : Test (Function.uncurry (sign κ η)) 1 := by
  refine ⟨Measurable.ite (lower_measurable κ η) measurable_const measurable_const,?_⟩
  rintro ⟨u,x⟩
  change |sign κ η u x| ≤ 1
  unfold sign
  split <;> norm_num

theorem sign_mean (u : U) (μ : Measure E) [IsFiniteMeasure μ] :
    (∫ x, sign κ η u x ∂μ) = μ.real (lower κ η u)ᶜ - μ.real (lower κ η u) := by
  have hs := (hahn κ η u).measurableSet
  have hi : Integrable (sign κ η u) μ :=
    ((sign_test κ η).comp measurable_prodMk_left).integrable μ
  rw [← integral_add_compl hs hi]
  have hl : ∀ᵐ x ∂μ.restrict (lower κ η u), sign κ η u x = -1 :=
    (ae_restrict_mem hs).mono fun x hx => ite_eq_left hx
  have hr : ∀ᵐ x ∂μ.restrict (lower κ η u)ᶜ, sign κ η u x = 1 :=
    (ae_restrict_mem hs.compl).mono fun x hx => ite_eq_right hx
  rw [integral_congr_ae hl,integral_congr_ae hr,setIntegral_const,setIntegral_const]
  simp only [smul_eq_mul]
  ring

theorem sign_eq (u : U) : tvDist (κ u) (η u) =
    (∫ x, sign κ η u x ∂κ u) - ∫ x, sign κ η u x ∂η u := by
  rw [(hahn κ η u).tvDist_eq,sign_mean,sign_mean]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
