module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill.Mass
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Convert.Rows
import Mathlib.Tactic

/-! Normalization of a finite product of weights with unit mean. This
applies both to the new centered Gaussian cutoffs and to the old
discarded center likelihoods. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill

open MeasureTheory Finset
open Four.Stream
open LeeYang (prior)
open scoped ENNReal

open Stiffness.Predict (lintegral_pi_prod)

theorem product_unit {T A : Type} [Fintype T] [DecidableEq T] [MeasurableSpace A]
    {μ : Measure A} [IsProbabilityMeasure μ]
    (S : Finset T) {g : T → A → ℝ} (hm : ∀ i, Measurable (g i))
    (hp : ∀ i z, 0 ≤ g i z) (hu : ∀ i, (∫⁻ z, ENNReal.ofReal (g i z) ∂μ) = 1) :
    (∫⁻ z, ENNReal.ofReal (∏ i ∈ S, g i (z i)) ∂Measure.pi fun _ : T => μ) = 1 := by
  let F (i : T) (z : A) := if i ∈ S then ENNReal.ofReal (g i z) else 1
  have hF (i : T) : Measurable (F i) := by
    by_cases h : i ∈ S
    · simp only [F, ite_eq_left h]
      exact (hm i).ennreal_ofReal
    simp only [F, ite_eq_right h]
    exact measurable_const
  have h1 (i : T) : (∫⁻ z, F i z ∂μ) = 1 := by
    by_cases h : i ∈ S
    · simp only [F, ite_eq_left h, hu]
    simp [F, h]
  have he (z : T → A) : ENNReal.ofReal (∏ i ∈ S, g i (z i)) = ∏ i, F i (z i) := by
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => hp i _)]
    simp only [F, prod_ite_mem, univ_inter]
  simp only [he]
  rw [lintegral_pi_prod (f := F) hF]
  exact prod_eq_one fun i _ => h1 i

theorem product_one {T : Type} [Fintype T] [DecidableEq T] {μ : Measure ℂ} [IsProbabilityMeasure μ]
    (S : Finset T) {g : T → ℂ → ℝ} (hm : ∀ i, Measurable (g i))
    (hp : ∀ i z, 0 ≤ g i z) (hu : ∀ i, (∫⁻ z, ENNReal.ofReal (g i z) ∂μ) = 1) :
    (∫⁻ z, ENNReal.ofReal (∏ i ∈ S, g i (z i)) ∂Measure.pi fun _ : T => μ) = 1 :=
  product_unit S hm hp hu

variable {N : ℕ+} {V E : Type} {β K : ℝ}

theorem cap_unit (hβ : 0 < β) (hK : 0 < K) :
    (∫⁻ z, ENNReal.ofReal (cap β K z) ∂row β) = 1 := by
  let S := {z : Bool → ℂ | 0 ≤ K ∧ ‖z true‖ ^ 2 + ‖z false‖ ^ 2 ≤ K ^ 2}
  have hm : MeasurableSet S := measurable_ball K
  let f : (Bool → ℂ) → ℝ := S.indicator fun _ => (ballMass β K)⁻¹
  have hi : Integrable f (row β) := (integrable_const _).indicator hm
  have hp (z : Bool → ℂ) : 0 ≤ f z := Set.indicator_nonneg
    (fun _ _ => inv_nonneg.mpr measureReal_nonneg) z
  have he (z : Bool → ℂ) : cap β K z = f z := by
    by_cases hz : 0 ≤ K ∧ ‖z true‖ ^ 2 + ‖z false‖ ^ 2 ≤ K ^ 2 <;> simp [cap, f, S, hz]
  simp only [he]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)]
  unfold f
  rw [integral_indicator_const _ hm, smul_eq_mul]
  change ENNReal.ofReal (ballMass β K * _) = _
  rw [mul_inv_cancel₀ (ballMass_pos hβ hK).ne', ENNReal.ofReal_one]

variable [Fintype V] [Fintype E]

instance fresh_probability (G : Graph N V E) : IsProbabilityMeasure (fresh G) := by
  unfold fresh
  infer_instance

theorem lintegral_weight (hβ : 0 < β) (hK : 0 < K) (I : Finset E) :
    (∫⁻ C, ENNReal.ofReal (weight β K I C)
      ∂Measure.pi fun _ : Center E => Normal.gauss β 0) = 1 := by
  classical
  have hm : Measurable fun z : E → Bool → ℂ => ENNReal.ofReal (∏ i ∈ I, cap β K (z i)) :=
    (Finset.measurable_prod _ fun i _ => (measurable_cap β K).comp
      (measurable_pi_apply i)).ennreal_ofReal
  refine ((Convert.curry_preserving E Bool (Normal.gauss β 0)).lintegral_comp hm).trans ?_
  exact product_unit I (μ := row β) (g := fun _ => cap β K)
    (fun _ => measurable_cap _ _) (fun _ => cap_nonneg _ _) (fun _ => cap_unit hβ hK)

theorem lintegral_fresh (G : Graph N V E) (hK : 0 < K) (I : Finset E) :
    (∫⁻ x, ENNReal.ofReal (weight G.β K I x.2) ∂fresh G) = 1 := by
  have hm : Measurable fun x : Base N V E => ENNReal.ofReal (weight G.β K I x.2) :=
    ((measurable_weight _ _ _).comp measurable_snd).ennreal_ofReal
  rw [fresh, lintegral_prod _ hm.aemeasurable]
  simp [lintegral_weight G.pos hK]

theorem fill_probability (G : Graph N V E) (hK : 0 < K) (I : Finset E) :
    IsProbabilityMeasure (fill G K I) := by
  refine ⟨?_⟩
  rw [fill, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact lintegral_fresh G hK I

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Fill
end
