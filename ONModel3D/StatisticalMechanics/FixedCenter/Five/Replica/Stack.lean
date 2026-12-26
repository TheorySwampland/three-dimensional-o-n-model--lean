module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica.Factor
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Change.Product
import Mathlib.Probability.Independence.Basic

/-! Product priors and posterior densities under the stacking map. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica

open MeasureTheory ProbabilityTheory Set Heat
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [Fintype κ]
local notation "E" => (ι → ℝ)
variable {σ : ℝ} {μ : Measure (ι → ℝ)} [IsProbabilityMeasure μ]

omit [Fintype ι] in
instance probability_stackPrior (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Type) [Fintype κ] : IsProbabilityMeasure (stackPrior μ κ) :=
  (Measure.isProbabilityMeasure_map_iff measurable_uncurry.aemeasurable).mpr inferInstance

omit [Fintype ι] in
theorem stackPrior_withDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (κ : Type) [Fintype κ] {f : E → ℝ≥0∞} (hf : Measurable f)
    [IsProbabilityMeasure (μ.withDensity f)] :
    stackPrior (μ.withDensity f) κ =
      (stackPrior μ κ).withDensity (fun z => ∏ a, f (Linear.replica z a)) :=
  map_uncurry_density (μ := fun _ : Option κ => μ) (f := fun _ => f)
    (fun _ => hf.aemeasurable) (fun _ => rfl)

theorem probability_conditional (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) :
    IsProbabilityMeasure (conditional μ b σ A) := by
  have hp (a : Option κ) := probability_post μ measurable_id
    (scale_pos b hσ a) (reading b A a)
  exact (Measure.isProbabilityMeasure_map_iff measurable_uncurry.aemeasurable).mpr inferInstance

theorem conditional_withDensity (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) :
    conditional μ b σ A = (stackPrior μ κ).withDensity
      (fun x => ENNReal.ofReal (stackFactor μ b σ A x)) := by
  have hp (a : Option κ) := probability_post μ measurable_id
    (scale_pos b hσ a) (reading b A a)
  have hm (a : Option κ) : Measurable (fun x => ENNReal.ofReal (factor μ b σ A a x)) :=
    ((continuous_factor μ b hσ a).measurable.comp (measurable_prodMk_right (y := A))).ennreal_ofReal
  unfold conditional
  rw [map_uncurry_density (μ := fun _ : Option κ => μ)
    (ν := fun a => post μ id (scale b σ a) (reading b A a))
    (f := fun a x => ENNReal.ofReal (factor μ b σ A a x))
    (fun a => (hm a).aemeasurable) (fun _ => rfl)]
  refine withDensity_congr_ae (ae_of_all _ fun x => ?_)
  exact (ENNReal.ofReal_prod_of_nonneg fun _ _ => (factor_pos μ b hσ _ _ _).le).symm

theorem conditional_map_replica (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) (a : Option κ) :
    (conditional μ b σ A).map (fun x => Linear.replica x a) =
      post μ id (scale b σ a) (reading b A a) := by
  let P := fun j => post μ id (scale b σ j) (reading b A j)
  have hp (j : Option κ) : IsProbabilityMeasure (P j) :=
    probability_post μ measurable_id (scale_pos b hσ j) _
  rw [conditional, Measure.map_map (measurable_replica a) measurable_uncurry]
  exact (measurePreserving_eval P a).map_eq

theorem conditional_map_pair (μ : Measure E) [IsProbabilityMeasure μ]
    (b : κ → Bool) (hσ : 0 < σ) (A : Signal ι) (i j : Option κ) (hij : i ≠ j) :
    (conditional μ b σ A).map (fun x => (Linear.replica x i, Linear.replica x j)) =
      (post μ id (scale b σ i) (reading b A i)).prod
        (post μ id (scale b σ j) (reading b A j)) := by
  let P := fun a => post μ id (scale b σ a) (reading b A a)
  have hp (a : Option κ) : IsProbabilityMeasure (P a) :=
    probability_post μ measurable_id (scale_pos b hσ a) _
  have h := iIndepFun_pi (μ := P) (X := fun _ => id) (fun _ => measurable_id.aemeasurable)
  have h1 := measurePreserving_eval P i
  have h2 := measurePreserving_eval P j
  rw [conditional, Measure.map_map
    ((measurable_replica i).prodMk (measurable_replica j)) measurable_uncurry]
  change (Measure.pi P).map (fun x => (Function.eval i x, Function.eval j x)) =
    (P i).prod (P j)
  rw [IndepFun.map_prod_eq_prod_map_map h1.aemeasurable h2.aemeasurable (h.indepFun hij),
    h1.map_eq, h2.map_eq]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Replica
end
