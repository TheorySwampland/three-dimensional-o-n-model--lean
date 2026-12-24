module

public import ONModel3D.StatisticalMechanics.Specification
import ONModel3D.StatisticalMechanics.ExternalField.Upper.Boundary
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.EntropyBoundary
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Products of readings of single sites in a Gibbs state. The law of one spin
given all others has a bounded density against the uniform law, and the mean of
a product over distinct sites is at most the product of the worst conditional
means, continuity/stem.md sections 2 and 3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The density of a finite pattern against independent uniform spins. -/
theorem patternLaw_le (hβ : 0 ≤ β) (Λ : Finset Site) (σ : SpinConfiguration N) :
    (patternLaw β Λ fun x => (σ x).val).toMeasure ≤
      ENNReal.ofReal (Real.exp (12 * β * Λ.card)) • reference N Λ := by
  let b (x : Site) : SpinSpace N := (σ x).val
  let K := 6 * β * Λ.card
  have hb (η : Pattern N Λ) : weight β Λ b η ∈ Set.Icc (Real.exp (-K)) (Real.exp K) := by
    let s := ∑ d ∈ incidentBonds Λ, ⟪field Λ b η d.1, field Λ b η (d.1 + Pi.single d.2 1)⟫_ℝ
    have hs : |s| ≤ 6 * Λ.card := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun d _ =>
        Upper.abs_bond_le (fun x => (norm_eq_of_mem_sphere _).le) Λ η _ _).trans ?_)
      rw [nsmul_eq_mul, mul_one]
      exact_mod_cast XY.Current.Label.card_incident_le Λ
    have he : weight β Λ b η = Real.exp (β * s) := rfl
    have h1 := mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hβ
    have h2 := mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hβ
    rw [he]
    exact ⟨Real.exp_le_exp.mpr (by unfold K; linarith only [h2]),
      Real.exp_le_exp.mpr (by unfold K; linarith only [h1])⟩
  have hz : Real.exp (-K) ≤ ∫ η, weight β Λ b η ∂reference N Λ := by
    refine le_trans (le_of_eq ?_) (integral_mono (integrable_const _) (integrable_weight β Λ b)
      fun η => (hb η).1)
    rw [integral_const, probReal_univ, one_smul]
  change (reference N Λ).withDensity (fun η => ENNReal.ofReal (weight β Λ b η /
    ∫ η, weight β Λ b η ∂reference N Λ)) ≤ _
  rw [← withDensity_const]
  refine withDensity_mono (ae_of_all _ fun η => ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ ((Real.exp_pos _).trans_le hz)]
  calc weight β Λ b η ≤ Real.exp K := (hb η).2
    _ = Real.exp (12 * β * Λ.card) * Real.exp (-K) := by
        rw [← Real.exp_add]
        exact congrArg Real.exp (by unfold K; ring)
    _ ≤ _ := mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le

/-- The mean of a function under the update of a region. -/
theorem lintegral_updateLaw (β : ℝ) (Λ : Finset Site) (σ : SpinConfiguration N)
    {F : SpinConfiguration N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ τ, F τ ∂(updateLaw β Λ σ).toMeasure =
      ∫⁻ η, F (fillRegion Λ σ η) ∂(patternLaw β Λ fun x => (σ x).val).toMeasure := by
  rw [updateLaw, volumeLaw, ProbabilityMeasure.toMeasure_map,
    lintegral_map hF (continuous_fill Λ σ).measurable]

/-- The law of one spin given all others against the uniform law. -/
theorem lintegral_site_le (hβ : 0 ≤ β) (x : Site) (σ : SpinConfiguration N)
    {f : Spin N → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ τ, f (τ x) ∂(updateLaw β {x} σ).toMeasure ≤
      ENNReal.ofReal (Real.exp (12 * β)) * ∫⁻ s, f s ∂sphereLaw N := by
  have hx : x ∈ ({x} : Finset Site) := Finset.mem_singleton_self x
  have hm : Measurable fun τ : SpinConfiguration N => f (τ x) := hf.comp (measurable_pi_apply x)
  rw [lintegral_updateLaw β {x} σ hm]
  have he (η : Pattern N {x}) : fillRegion {x} σ η x = η ⟨x, hx⟩ := dite_eq_left hx
  simp only [he]
  refine (lintegral_mono' (patternLaw_le hβ {x} σ) le_rfl).trans_eq ?_
  rw [lintegral_smul_measure, smul_eq_mul, Finset.card_singleton, Nat.cast_one, mul_one]
  exact congrArg _ ((measurePreserving_eval (fun _ : ↥({x} : Finset Site) => sphereLaw N)
    ⟨x, hx⟩).lintegral_comp hf)

/-- The DLR equations for nonnegative measurable functions. -/
theorem lintegral_gibbs (hν : IsGibbsState β ν) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ σ, F σ ∂ν.toMeasure = ∫⁻ σ, ∫⁻ τ, F τ ∂(updateLaw β Λ σ).toMeasure ∂ν.toMeasure := by
  conv_lhs => rw [← (gibbs_iff_specification β ν).mp hν Λ]
  exact Measure.lintegral_bind (specification N β Λ).measurable.aemeasurable hF.aemeasurable

/-- The mean of a product over distinct sites is at most the product of the
worst conditional means. -/
theorem lintegral_prod_le (hν : IsGibbsState β ν) (A : Finset Site) {f : Site → Spin N → ℝ≥0∞}
    (hf : ∀ x, Measurable (f x)) {κ : Site → ℝ≥0∞}
    (h : ∀ x ∈ A, ∀ σ : SpinConfiguration N, ∫⁻ τ, f x (τ x) ∂(updateLaw β {x} σ).toMeasure ≤ κ x) :
    ∫⁻ σ, ∏ x ∈ A, f x (σ x) ∂ν.toMeasure ≤ ∏ x ∈ A, κ x := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert x A hx ih =>
    have hm (A : Finset Site) : Measurable fun σ : SpinConfiguration N => ∏ y ∈ A, f y (σ y) :=
      Finset.measurable_prod _ fun y _ => (hf y).comp (measurable_pi_apply y)
    rw [lintegral_gibbs hν {x} (hm _), Finset.prod_insert hx]
    have h1 (σ : SpinConfiguration N) :
        ∫⁻ τ, ∏ y ∈ insert x A, f y (τ y) ∂(updateLaw β {x} σ).toMeasure ≤
          κ x * ∏ y ∈ A, f y (σ y) := by
      have h2 (η : Pattern N {x}) : ∏ y ∈ insert x A, f y (fillRegion {x} σ η y) =
          f x (fillRegion {x} σ η x) * ∏ y ∈ A, f y (σ y) := by
        rw [Finset.prod_insert hx]
        refine congrArg _ (Finset.prod_congr rfl fun y hy => congrArg _ ?_)
        refine dite_eq_right fun he => hx ?_
        rwa [← Finset.mem_singleton.mp he]
      have h3 : Measurable fun τ : SpinConfiguration N => f x (τ x) :=
        (hf x).comp (measurable_pi_apply x)
      have h4 : Measurable fun η : Pattern N {x} => f x (fillRegion {x} σ η x) :=
        h3.comp (continuous_fill {x} σ).measurable
      rw [lintegral_updateLaw β {x} σ (hm _)]
      simp only [h2]
      rw [lintegral_mul_const _ h4, ← lintegral_updateLaw β {x} σ h3]
      exact mul_le_mul_left (h x (Finset.mem_insert_self x A) σ) _
    refine (lintegral_mono h1).trans ?_
    rw [lintegral_const_mul _ (hm A)]
    exact mul_le_mul_right (ih fun y hy => h y (Finset.mem_insert_of_mem hy)) _

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
