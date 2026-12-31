module

public import ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius.Sphere
import ONModel3D.StatisticalMechanics.Stiffness.Predict.Polar

/-! The periodic marginal comparison charges a bounded amount for
each distinct site. The inverse heights are integrated after this
comparison, without a pointwise bound on their product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius

open Filter MeasureTheory PhaseDiagram
open Posterior (expense expense_pos marginal_le continuous_sample)
open Stiffness.Predict (lintegral_pi_prod)
open scoped ENNReal

variable {N : ℕ+} {I T : Type} [Fintype I] [AddCommGroup T] [Fintype T]
    {β h K : ℝ}

private theorem independent (hK : ∫⁻ s, ENNReal.ofReal (price s) ∂sphereLaw N ≤ ENNReal.ofReal K)
    (I : Type) [Fintype I] :
    (∫⁻ σ, ∏ i, ENNReal.ofReal (price (σ i)) ∂spinProduct N I) ≤
      (ENNReal.ofReal K)^Fintype.card I := by
  rw [spinProduct,lintegral_pi_prod (f := fun _ s => ENNReal.ofReal (price s))
    (fun _ => measurable_price.ennreal_ofReal),Finset.prod_const,Finset.card_univ]
  exact pow_le_pow_left₀ zero_le hK _

theorem moment_embedding (β h : ℝ) (p : Site →+ T) (j : I ↪ T) (hk : 0 ≤ K)
    (hK : ∫⁻ s, ENNReal.ofReal (price s) ∂sphereLaw N ≤ ENNReal.ofReal K) :
    (∫⁻ σ, ∏ i, ENNReal.ofReal (price (σ (j i))) ∂Ghost.law N β p h) ≤
      ENNReal.ofReal ((expense β h * K)^Fintype.card I) := by
  let F (η : I → Spin N) := ∏ i, ENNReal.ofReal (price (η i))
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    measurable_price.ennreal_ofReal.comp (measurable_pi_apply i)
  have hp := (expense_pos β h).le
  have hb : (∫⁻ σ, F σ ∂spinProduct N I) ≤ (ENNReal.ofReal K)^Fintype.card I :=
    independent hK I
  change (∫⁻ σ, F (σ ∘ j) ∂Ghost.law N β p h) ≤ _
  rw [← lintegral_map hF (continuous_sample N j).measurable]
  refine (lintegral_mono' (marginal_le N β h p j) le_rfl).trans ?_
  rw [lintegral_smul_measure,smul_eq_mul]
  refine (mul_le_mul_right hb _).trans ?_
  rw [ENNReal.ofReal_pow hp,← mul_pow,← ENNReal.ofReal_mul hp]
  rw [ENNReal.ofReal_pow (mul_nonneg hp hk)]

theorem moment (hN : 2 ≤ N.val) (β : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {T : Type} [AddCommGroup T] [Fintype T] (p : Site →+ T)
      (h : ℝ), 0 < h → h ≤ 1 → ∀ S : Finset T,
        Integrable (fun σ => ∏ i ∈ S, price (σ i)) (Ghost.law N β p h) ∧
        (∫ σ, ∏ i ∈ S, price (σ i) ∂Ghost.law N β p h) ≤ B^S.card := by
  obtain ⟨K,hK,hk⟩ := price_bound hN
  have he : 1 ≤ expense β 1 := Real.one_le_exp (by positivity)
  refine ⟨expense β 1 * K,one_le_mul_of_one_le_of_one_le he hK,?_⟩
  intro T _ _ p h hh hu S
  let μ := Ghost.law N β p h
  let F (σ : T → Spin N) := ∏ i ∈ S, price (σ i)
  have hF : Measurable F := Finset.measurable_prod _ fun i _ =>
    measurable_price.comp (measurable_pi_apply i)
  have h₀ : 0 ≤ᵐ[μ] F := ae_of_all _ fun _ => Finset.prod_nonneg fun _ _ => price_nonneg _
  have hb : (∫⁻ σ, ENNReal.ofReal (F σ) ∂μ) ≤
      ENNReal.ofReal ((expense β 1 * K)^S.card) := by
    have hj := moment_embedding β h p (Function.Embedding.subtype (· ∈ S)) (zero_le_one.trans hK) hk
    rw [Fintype.card_coe] at hj
    have he' : expense β h ≤ expense β 1 := by
      rw [expense,expense,abs_of_pos hh,abs_one,Real.exp_le_exp]
      linarith only [hu]
    refine le_trans (le_of_eq ?_) (hj.trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_nonneg (expense_pos _ _).le (zero_le_one.trans hK))
        (mul_le_mul_of_nonneg_right he' (zero_le_one.trans hK)) _)))
    refine lintegral_congr fun σ => ?_
    unfold F
    rw [ENNReal.ofReal_prod_of_nonneg (fun _ _ => price_nonneg _)]
    exact (Finset.prod_coe_sort S fun i => ENNReal.ofReal (price (σ i))).symm
  have hi : Integrable F μ :=
    ⟨hF.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal h₀).mpr
      (hb.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi,?_⟩
  change (∫ σ, F σ ∂μ) ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae h₀ hF.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hb).trans_eq
    (ENNReal.toReal_ofReal (pow_nonneg
      (mul_nonneg (zero_le_one.trans he) (zero_le_one.trans hK)) _))

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Resistance.Radius
end
