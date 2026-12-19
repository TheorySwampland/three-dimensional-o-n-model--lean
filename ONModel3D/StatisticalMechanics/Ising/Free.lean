module

public import ONModel3D.StatisticalMechanics.Ising.Box
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! The free volume with negative exterior extension decodes to the exact
Boolean free-box law. In particular the whole free sequence converges for
one spin component at every nonnegative inverse temperature. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Ising

open Filter MeasureTheory
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply coordinate inner_eq_mul mass)
open scoped Topology InnerProductSpace

open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig freeBoxLaw freeBoxMass freeBoxMass_nonneg extendBoxConfig boxExpectation)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 1)}

theorem encode_extension (r : ℕ) (η : BoxConfig r) :
    configEquiv (extendBoxConfig η) = fillRegion (box r) (fun _ => spinEquiv false)
      (patternEquiv (box r) η) := by
  funext x
  change spinEquiv (extendBoxConfig η x) = _
  by_cases hx : x ∈ box r
  · have hx' : x ∈ ConstructiveQFT.Model.Ising3D.ScalingLimit.box r := hx
    rw [extendBoxConfig, dite_eq_left hx', fillRegion, dite_eq_left hx]
    rfl
  · have hx' : x ∉ ConstructiveQFT.Model.Ising3D.ScalingLimit.box r := hx
    rw [extendBoxConfig, dite_eq_right hx', fillRegion, dite_eq_right hx]

theorem integral_freeBoxLaw_real (β : ℝ) (r : ℕ) (F : (Site → Bool) → ℝ) :
    (∫ σ, F σ ∂(freeBoxLaw β r).toMeasure) =
      boxExpectation r β .free (fun η => F (extendBoxConfig η)) := by
  change (∫ σ, F σ ∂Measure.sum (fun τ : BoxConfig r =>
    ENNReal.ofReal (freeBoxMass β τ) • Measure.dirac (extendBoxConfig τ))) = _
  rw [integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top), tsum_fintype, boxExpectation,
    Finset.sum_div]
  exact Finset.sum_congr rfl fun η _ => by
    rw [ENNReal.toReal_ofReal (freeBoxMass_nonneg β r η), freeBoxMass, smul_eq_mul,
      div_mul_eq_mul_div, mul_comm]

theorem encode_freeBoxLaw (β : ℝ) (r : ℕ) :
    lawEquiv.symm (freeBoxLaw β r) =
      volumeLaw β (box r) 0 (fun _ => spinEquiv false) := by
  apply ext_of_observe
  intro S F
  change (∫ σ, observe F σ ∂(freeBoxLaw β r).toMeasure.map configEquiv) = _
  rw [integral_map continuous_encode.measurable.aemeasurable
    (observe F).continuous.aestronglyMeasurable, integral_freeBoxLaw_real, integral_volumeLaw,
    finiteExpectation_free]
  simp only [encode_extension]
  rfl

theorem free_of_boolean
    (hν : ConstructiveQFT.Model.Ising3D.ScalingLimit.IsFreeBoundaryState β (lawEquiv ν)) :
    IsFreeBoundaryState β ν := by
  apply (isFreeBoundaryState_iff_tendsto β ν (fun _ _ => spinEquiv false)).mpr
  have hc : Continuous lawEquiv.symm := ProbabilityMeasure.continuous_map continuous_encode
  have ht := (hc.tendsto _).comp hν.tendsto_freeBoxLaw
  rw [Equiv.symm_apply_apply] at ht
  exact ht.congr' (Eventually.of_forall fun r => encode_freeBoxLaw β r)

theorem exists_unique_free_one (hβ : 0 ≤ β) :
    ∃! ν : ProbabilityMeasure (SpinConfiguration 1), IsFreeBoundaryState β ν := by
  obtain ⟨μ,hμ⟩ :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.exists_freeBoundaryState_of_nonneg hβ
  have hf : IsFreeBoundaryState β (lawEquiv.symm μ) := free_of_boolean (by
    rw [Equiv.apply_symm_apply]
    exact hμ)
  exact ⟨_,hf,fun _ h => free_unique h hf⟩

/-- In the other direction, a Boolean pattern indicator is a continuous
cylinder test because the one-spin space is finite and Hausdorff. -/
theorem boolean_of_free (hν : IsFreeBoundaryState β ν) :
    Ising3D.IsFreeBoundaryState β (lawEquiv ν) := by
  classical
  intro S p
  let E := {σ : Ising3D.SpinConfiguration | ∀ i : ↥S, σ i.val = p i}
  have he : MeasurableSet E := by
    simp only [E, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
  let F : C(Pattern 1 S, ℝ) := by
    have : Finite (Spin 1) := Finite.of_equiv Bool spinEquiv
    exact ⟨fun η => if ∀ i : ↥S, (patternEquiv S).symm η i = p i then 1 else 0,
      continuous_of_discreteTopology⟩
  have hm : (∫ σ, observe F σ ∂ν.toMeasure) = ((lawEquiv ν).toMeasure E).toReal := by
    have hi : ∀ σ, observe F σ = E.indicator (fun _ => (1 : ℝ)) (configEquiv.symm σ) := by
      intro σ
      simp only [Set.indicator, E, Set.mem_ofPred_eq]
      rfl
    rw [← integral_encoded ν (observe F).continuous hi, integral_indicator he,
      setIntegral_const, smul_eq_mul, mul_one, measureReal_def]
  have ht : Tendsto (fun r => freeExpectation β r S F) atTop
      (𝓝 (∫ σ, observe F σ ∂ν.toMeasure)) := hν S F
  rw [hm] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_subset_box S] with r hr
  rw [freeExpectation, dite_eq_left hr, finiteExpectation_free, Ising3D.boxCylinderProbability]
  apply congrArg (Ising3D.boxExpectation r β .free)
  funext η
  change F (patternEquiv S (fun i => η ⟨i.val,hr i.property⟩)) = _
  simp only [F, ContinuousMap.coe_mk, Equiv.symm_apply_apply]
  have hi : (∀ i : ↥S, η ⟨i.val,hr i.property⟩ = p i) ↔
      ∀ i : ↥S, ∃ h : i.val ∈ Ising3D.box r, η ⟨i.val,h⟩ = p i :=
    ⟨fun h i => ⟨hr i.property,h i⟩,fun h i => (h i).choose_spec⟩
  simp only [hi]

theorem free_iff_boolean (ν : ProbabilityMeasure (SpinConfiguration 1)) (β : ℝ) :
    IsFreeBoundaryState β ν ↔ Ising3D.IsFreeBoundaryState β (lawEquiv ν) :=
  ⟨boolean_of_free, free_of_boolean⟩

end QFTModel.ONModel3D.StatisticalMechanics.Ising
end
