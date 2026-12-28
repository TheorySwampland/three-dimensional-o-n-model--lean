module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Gap

/-! # Comparing the two posterior draws on a fixed retained table

The missing report coordinates depend only on the second endpoint.
The observed statistic depends only on the first endpoint. Integrating
the fresh noise produces a bounded test of those two spin patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open scoped ProbabilityTheory ENNReal

open Gap.Report (Test)

variable {I J : Type} [Fintype I] [Fintype J]
    {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}
    {f : Noise I → SpinConfiguration 2 → ℝ}

def probe (e : J ↪ I) (S : I × Fin 2 → Observable) (f : Noise I → SpinConfiguration 2 → ℝ)
    (y : Noise J) (σ τ : SpinConfiguration 2) : ℝ :=
  ∫ z, f (added e S y τ z) σ ∂Grid.noise I

omit [Fintype J] in
theorem probe_test (e : J ↪ I) (hS : ∀ u, Measurable (S u)) (hf : Test (Function.uncurry f) 1)
    (y : Noise J) : Test (Function.uncurry (probe e S f y)) 1 := by
  have hu : Measurable fun p : (SpinConfiguration 2 × SpinConfiguration 2) × Noise I =>
      added e S y p.1.2 p.2 :=
    (measurable_added e hS).comp (measurable_const.prodMk
      (measurable_fst.snd.prodMk measurable_snd))
  have ht := hf.comp (hu.prodMk measurable_fst.fst)
  exact ⟨(ht.1.stronglyMeasurable.integral_prod_right' (ν := Grid.noise I)).measurable,
    fun p => (ht.comp (measurable_prodMk_left (x := p))).mean (Grid.noise I)⟩

theorem fresh_eq (ν : Grid.Law) (e : J ↪ I) (hS : ∀ u, Measurable (S u))
    (hT : ∀ u, Measurable (T u)) (hf : Test (Function.uncurry f) 1)
    (y : Noise J) (τ : SpinConfiguration 2) :
    lift e S (fresh ν e T f) y τ =
      ∫ σ, probe e S f y σ τ ∂post ν T y := by
  have := post_probability ν hT y
  have hm : Measurable (added e S y τ) :=
    (measurable_added e hS).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
  have ht : Test (fun p : Noise I × SpinConfiguration 2 => f (added e S y τ p.1) p.2) 1 :=
    hf.comp (hm.prodMap measurable_id)
  unfold lift fresh probe
  simp only [retained_added]
  exact integral_integral_swap (ht.integrable ((Grid.noise I).prod (post ν T y)))

theorem comparison (ν : Grid.Law) (e : J ↪ I) (hS : ∀ u, Measurable (S u))
    (hT : ∀ u, Measurable (T u))
    {A B : Finset Site} (ha : ∀ y, DependsOn (f y) (A : Set Site))
    (hb : ∀ i, i ∉ Set.range e → ∀ c, DependsOn (S (i,c)) (B : Set Site))
    (hf : Test (Function.uncurry f) 1) (y : Noise J) :
    (∫ τ, lift e S f y τ ∂post ν T y) -
      (∫ τ, lift e S (fresh ν e T f) y τ ∂post ν T y) ≤ Endpoint.gap (post ν T y) A B := by
  have := post_probability ν hT y
  simp only [fresh_eq ν e hS hT hf]
  refine gap_bound _ (probe_test e hS hf y) ?_ ?_
  · intro τ σ σ' he
    exact integral_congr_ae (.of_forall fun _ => ha _ he)
  · intro σ τ τ' he
    refine integral_congr_ae (.of_forall fun z => ?_)
    exact congrArg (fun u => f u σ) (added_depends e hb y z he)

theorem compare_mean (ν : Grid.Law) (e : J ↪ I) (hS : ∀ u, Measurable (S u))
    (hT : ∀ u, Measurable (T u)) (he : ∀ j c, T (j,c) = S (e j,c))
    {A B : Finset Site} (ha : ∀ y, DependsOn (f y) (A : Set Site))
    (hb : ∀ i, i ∉ Set.range e → ∀ c, DependsOn (S (i,c)) (B : Set Site))
    (hf : Test (Function.uncurry f) 1) :
    (∫ p, f (output S p) p.1 ∂ν.toMeasure.prod (Grid.noise I)) -
      (∫ p, fresh ν e T f (output S p) p.1 ∂ν.toMeasure.prod (Grid.noise I)) ≤
        Endpoint.tv ν T A B := by
  have hg := fresh_test ν e hT hf
  rw [lifted ν e hS hT he hf,lifted ν e hS hT he hg,
    ← integral_sub (integrated_lift ν e hS hT hf) (integrated_lift ν e hS hT hg)]
  exact integral_mono ((integrated_lift ν e hS hT hf).sub (integrated_lift ν e hS hT hg))
    ((Endpoint.gap_kernel (Endpoint.base ν hT) A B).integrable _)
    (fun p => comparison ν e hS hT ha hb hf (output T p))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
