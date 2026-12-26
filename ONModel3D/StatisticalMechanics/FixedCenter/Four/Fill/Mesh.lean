module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Normalize
import Mathlib.Tactic

/-! Normalize the fresh mesh law. The eight real innovations belonging
to a marked edge are cut off as eight entire paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

variable {N : ℕ+} {V E : Type} [DecidableEq V] [DecidableEq E]
  {G : Graph N V E} {I : Finset E} {β K R Δ : ℝ} {m : ℕ}

omit [DecidableEq V] [DecidableEq E] in
theorem worldWeight_nonneg (G : Graph N V E) (Δ K R : ℝ) (I : Finset E)
    (x : World N V E m) : 0 ≤ worldWeight G Δ K R I x :=
  mul_nonneg (weight_nonneg _ _ _ _) (Clip.normalized_nonneg _ _ _ _)

omit [DecidableEq V] [DecidableEq E] in
theorem measurable_worldWeight [Fintype E] (G : Graph N V E) (m : ℕ) (Δ K R : ℝ) (I : Finset E) :
    Measurable (worldWeight (m := m) G Δ K R I) :=
  ((measurable_weight _ _ _).comp measurable_fst.snd).mul
    ((Clip.continuous_normalized _ _ _ _).measurable.comp measurable_snd)

omit [DecidableEq V] [DecidableEq E] in
theorem normalized_le (I : Finset E) (hκ : 1/2 ≤ Clip.κ m Δ R)
    (W : Mesh.Sample m (Index E)) :
    Clip.normalized Δ R (indices I) W ≤ Real.exp (8 * I.card) := by
  refine (Clip.normalized_le hκ W).trans ?_
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ zero_le_two h2 _).trans_eq ?_
  rw [← Real.exp_natCast_mul, card_indices, mul_one]
  push_cast
  rfl

variable [Fintype E]

omit [DecidableEq V] [DecidableEq E] in
theorem measurableSet_keep (K : ℝ) (I : Finset E) :
    MeasurableSet {x : Base N V E | Keep K I x} := by
  simp only [Keep, Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurableSet_le (by fun_prop) measurable_const

variable [Fintype V]

omit [DecidableEq V] [DecidableEq E] in
instance freshWorld_probability (G : Graph N V E) (m : ℕ) (Δ : ℝ) :
    IsProbabilityMeasure (freshWorld G m Δ) := by
  unfold freshWorld
  infer_instance

omit [DecidableEq V] [DecidableEq E] in
theorem lintegral_worldWeight (G : Graph N V E) (hK : 0 < K) (hκ : 0 < Clip.κ m Δ R)
    (I : Finset E) :
    (∫⁻ x, ENNReal.ofReal (worldWeight G Δ K R I x) ∂freshWorld G m Δ) = 1 := by
  have hu : Measurable fun q : Base N V E => ENNReal.ofReal (weight G.β K I q.2) :=
    ((measurable_weight _ _ _).comp measurable_snd).ennreal_ofReal
  have hv := (Clip.continuous_normalized m Δ R (indices I)).measurable.ennreal_ofReal
  simp only [freshWorld, worldWeight, ENNReal.ofReal_mul (weight_nonneg _ _ _ _)]
  rw [lintegral_prod_mul hu.aemeasurable hv.aemeasurable, lintegral_fresh G hK,
    Clip.lintegral_normalized _ _ _ _ hκ, one_mul]

omit [DecidableEq V] [DecidableEq E] in
theorem refill_probability (G : Graph N V E) (hK : 0 < K) (hκ : 0 < Clip.κ m Δ R)
    (I : Finset E) : IsProbabilityMeasure (refill G m Δ K R I) := by
  refine ⟨?_⟩
  rw [refill, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_worldWeight G hK hκ I

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
