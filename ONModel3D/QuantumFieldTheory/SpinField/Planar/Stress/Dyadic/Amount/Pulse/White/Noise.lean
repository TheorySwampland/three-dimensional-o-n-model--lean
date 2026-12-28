module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Amount.Pulse.White

/-! Recombining a white extension gives the original Gaussian law and preserves all posterior moments. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.White

open MeasureTheory ProbabilityTheory InformationTheory Filter
open scoped ProbabilityTheory ENNReal

open Matrix Displacement.Report.Gaussian
open StatisticalMechanics.FixedCenter.Five
open Posterior.Precision

variable {Ω I J K : Type} [MeasurableSpace Ω] [Fintype I] [Fintype J] [Fintype K]

variable [DecidableEq I] {A : Matrix I J ℝ}

theorem noise_preserving (h : A * Aᵀ = 1) :
    MeasurePreserving (fun z => A *ᵥ z) (Heat.noise J) (Heat.noise I) := by
  have he := (fuse_preserving A (0 : Matrix I Unit ℝ) (by simp [h])).map_eq
  have hf : fuse A (0 : Matrix I Unit ℝ) = (fun z => A *ᵥ z) ∘ Prod.fst := by
    funext z
    simp [fuse]
  rw [hf, ← Measure.map_map (measurable_matrix A) measurable_fst,
    Measure.map_fst_prod, measure_univ, one_smul] at he
  exact ⟨measurable_matrix A,he⟩

theorem recover_preserving (h : A * Aᵀ = 1) (μ : Measure Ω) [IsFiniteMeasure μ] :
    MeasurePreserving (recover A) (μ.prod (Heat.noise J)) (μ.prod (Heat.noise I)) :=
  (MeasurePreserving.id μ).prod (noise_preserving h)

theorem integral_recover (h : A * Aᵀ = 1) (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : Sample Ω I → ℝ} (hF : Measurable F) :
    (∫ p, F (recover A p) ∂μ.prod (Heat.noise J)) = ∫ p, F p ∂μ.prod (Heat.noise I) := by
  have hm := recover_preserving h μ
  rw [← hm.map_eq, integral_map_of_stronglyMeasurable hm.measurable hF.stronglyMeasurable]

theorem square_project (h : A * Aᵀ = 1) (μ : ProbabilityMeasure Ω)
    {S : I → Ω → ℝ} (hS : ∀ i, Measurable (S i)) {X : Ω → ℝ} (hX : Measurable X)
    (c : ℝ) :
    (∫ p, (mean μ (project A S) X p - c)^2 ∂μ.toMeasure.prod (Heat.noise J)) =
      ∫ p, (mean μ S X p - c)^2 ∂μ.toMeasure.prod (Heat.noise I) := by
  simp_rw [mean_project h]
  exact integral_recover h μ.toMeasure (F := fun p => (mean μ S X p - c)^2)
    (((measurable_mean μ hS hX).sub measurable_const).pow_const _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Pulse.White
end
