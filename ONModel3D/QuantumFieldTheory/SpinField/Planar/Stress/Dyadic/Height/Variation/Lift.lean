module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Bayes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Combine

/-! # Averaging first over the missing coordinates

A bounded test of the large table can be evaluated using only the
retained data, a draw from their posterior, and independent noise for
the remaining rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)
open Root

variable {I J : Type} [Fintype I] [Fintype J]
    {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}
    {f : Noise I → SpinConfiguration 2 → ℝ}

def lift (e : J ↪ I) (S : I × Fin 2 → Observable)
    (f : Noise I → SpinConfiguration 2 → ℝ) (y : Noise J) (τ : SpinConfiguration 2) : ℝ :=
  ∫ z, f (added e S y τ z) τ ∂Grid.noise I

omit [Fintype J] in
theorem lift_test (e : J ↪ I) (hS : ∀ u, Measurable (S u)) (hf : Test (Function.uncurry f) 1) :
    Test (Function.uncurry (lift e S f)) 1 := by
  have ht : Test (fun p : (Noise J × SpinConfiguration 2) × Noise I =>
      f (added e S p.1.1 p.1.2 p.2) p.1.2) 1 :=
    hf.comp (((measurable_added e hS).comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd))).prodMk
        measurable_fst.snd)
  exact ⟨(ht.1.stronglyMeasurable.integral_prod_right' (ν := Grid.noise I)).measurable,
    fun p => (ht.comp (measurable_prodMk_left (x := p))).mean (Grid.noise I)⟩

theorem lifted (ν : Grid.Law) (e : J ↪ I) (hS : ∀ u, Measurable (S u))
    (hT : ∀ u, Measurable (T u)) (he : ∀ j c, T (j,c) = S (e j,c))
    (hf : Test (Function.uncurry f) 1) :
    (∫ p, f (output S p) p.1 ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, ∫ τ, lift e S f (output T p) τ ∂post ν T (output T p)
        ∂ν.toMeasure.prod (Grid.noise J) :=
  (integral_added ν e hS he hf).trans (average ν hT (lift_test e hS hf))

def fresh (ν : Grid.Law) (e : J ↪ I) (T : J × Fin 2 → Observable)
    (f : Noise I → SpinConfiguration 2 → ℝ) (y : Noise I) (_ : SpinConfiguration 2) : ℝ :=
  ∫ σ, f y σ ∂post ν T (Trim.noise e y)

theorem fresh_test (ν : Grid.Law) (e : J ↪ I) (hT : ∀ u, Measurable (T u))
    (hf : Test (Function.uncurry f) 1) :
    Test (Function.uncurry (fresh ν e T f)) 1 :=
  (integrate_post ν hT (Trim.preserving_noise e).measurable hf).comp measurable_fst

theorem integrated_lift (ν : Grid.Law) (e : J ↪ I)
    (hS : ∀ u, Measurable (S u)) (hT : ∀ u, Measurable (T u))
    (hf : Test (Function.uncurry f) 1) :
    Integrable (fun p => ∫ τ, lift e S f (output T p) τ ∂post ν T (output T p))
      (ν.toMeasure.prod (Grid.noise J)) :=
  ((integrate_post ν hT measurable_id (lift_test e hS hf)).comp
    (measurable_output hT)).integrable _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
