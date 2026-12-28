module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Variation.Noise
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV

/-! # Coupling an old table and the additional reports

Keep the entire old observation fixed and add precisely the remaining
signals with fresh noise. This realizes the original large table on
the product of the two source spaces with a common configuration. -/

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

variable {I J : Type} {S : I × Fin 2 → Observable} {T : J × Fin 2 → Observable}

def added (e : J ↪ I) (S : I × Fin 2 → Observable) (y : Noise J)
    (σ : SpinConfiguration 2) (z : Noise I) : Noise I :=
  combine e y (output S (σ,z))

theorem retained_added (e : J ↪ I) (S : I × Fin 2 → Observable)
    (y : Noise J) (σ : SpinConfiguration 2) (z : Noise I) :
    Trim.noise e (added e S y σ z) = y := by
  funext p
  exact combine_kept e y _ p.1 p.2

theorem measurable_added (e : J ↪ I) (hS : ∀ u, Measurable (S u)) :
    Measurable fun p : Noise J × SpinConfiguration 2 × Noise I =>
      added e S p.1 p.2.1 p.2.2 :=
  (measurable_combine e).comp (measurable_fst.prodMk ((measurable_output hS).comp measurable_snd))

theorem added_depends (e : J ↪ I) {B : Finset Site}
    (hS : ∀ i, i ∉ Set.range e → ∀ c, DependsOn (S (i,c)) (B : Set Site))
    (y : Noise J) (z : Noise I) :
    DependsOn (fun σ => added e S y σ z) (B : Set Site) := by
  intro σ τ he
  funext ⟨i,c⟩
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    simp only [added,combine_kept]
  simp only [added,combine_other _ _ _ _ _ hi,output,hS i hi c he]

theorem added_eq (e : J ↪ I) (he : ∀ j c, T (j,c) = S (e j,c))
    (p : Source J) (z : Noise I) :
    output S (p.1,combine e p.2 z) = added e S (output T p) p.1 z := by
  funext ⟨i,c⟩
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := hi
    simp only [added,output,combine_kept,he]
  simp only [added,output,combine_other _ _ _ _ _ hi]

variable [Fintype I] [Fintype J]

def joined (e : J ↪ I) (z : Source J × Noise I) : Source I :=
  (z.1.1,combine e z.1.2 z.2)

theorem joined_preserving (ν : Grid.Law) (e : J ↪ I) :
    MeasurePreserving (joined e)
      ((ν.toMeasure.prod (Grid.noise J)).prod (Grid.noise I))
      (ν.toMeasure.prod (Grid.noise I)) :=
  ((MeasurePreserving.id ν.toMeasure).prod (preserving_combine e)).comp
    (measurePreserving_prodAssoc ν.toMeasure (Grid.noise J) (Grid.noise I))

theorem integral_added (ν : Grid.Law) (e : J ↪ I)
    (hS : ∀ u, Measurable (S u)) (he : ∀ j c, T (j,c) = S (e j,c))
    {f : Noise I → SpinConfiguration 2 → ℝ} (hf : Test (Function.uncurry f) 1) :
    (∫ p, f (output S p) p.1 ∂ν.toMeasure.prod (Grid.noise I)) =
      ∫ p, ∫ z, f (added e S (output T p) p.1 z) p.1 ∂Grid.noise I
        ∂ν.toMeasure.prod (Grid.noise J) := by
  have hp := joined_preserving ν e
  have ht : Test (fun p => f (output S p) p.1) 1 :=
    hf.comp ((measurable_output hS).prodMk measurable_fst)
  have hh := integral_map_of_stronglyMeasurable
    (μ := (ν.toMeasure.prod (Grid.noise J)).prod (Grid.noise I)) hp.measurable ht.1.stronglyMeasurable
  rw [hp.map_eq] at hh
  have hi : Integrable (fun p => f (output S (joined e p)) (joined e p).1)
      ((ν.toMeasure.prod (Grid.noise J)).prod (Grid.noise I)) :=
    (ht.comp hp.measurable).integrable _
  refine hh.trans ((integral_prod _ hi).trans ?_)
  simp only [joined,added_eq e he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Height.Variation
end
