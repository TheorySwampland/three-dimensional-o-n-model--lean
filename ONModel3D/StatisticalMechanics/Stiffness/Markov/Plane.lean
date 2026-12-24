module

public import ONModel3D.StatisticalMechanics.Stiffness.Markov.Half

/-! The conditional mean of an integrable reading of one closed half-space,
given the opposite closed half-space, is its conditional mean given the
common plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov

open Filter MeasureTheory
open LayerChain CenterPlane

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)} {k : Fin 3}

local notation "𝔼[" F " | " U "]" => MeasureTheory.condExp (observed N U)
  (ProbabilityMeasure.toMeasure μ) F

theorem mean_mul (U : Set Site) {F : SpinConfiguration N → ℝ} (hF : Integrable F μ.toMeasure)
    (G : C(SpinConfiguration N,ℝ)) :
    (∫ σ, F σ * 𝔼[⇑G | U] σ ∂μ.toMeasure) = ∫ σ, 𝔼[F | U] σ * G σ ∂μ.toMeasure := by
  have hE : Integrable 𝔼[F | U] μ.toMeasure := integrable_condExp
  have hb := abs_condExp_le (μ := μ) U G
  have hm : AEStronglyMeasurable 𝔼[⇑G | U] μ.toMeasure :=
    integrable_condExp.aestronglyMeasurable
  refine (integral_mul_condExp hF stronglyMeasurable_condExp (hF.mul_bdd hm hb)).trans ?_
  simp only [mul_comm (𝔼[F | U] _)]
  exact (integral_mul_condExp (integrable G μ) stronglyMeasurable_condExp
    (hE.bdd_mul G.continuous.aestronglyMeasurable (.of_forall G.norm_coe_le_norm))).symm

private theorem centered_eq (h : Determined β μ) {T G : C(SpinConfiguration N,ℝ)}
    (hT : DependsOn (⇑T) {y : Site | y k ≤ 0}) (hG : DependsOn (⇑G) {y : Site | 0 ≤ y k}) :
    (∫ σ, G σ * T σ ∂μ.toMeasure) = ∫ σ, G σ * 𝔼[⇑T | plane k] σ ∂μ.toMeasure := by
  have hc := integral_centered h hT hG
  simp only [Pi.sub_apply,mul_sub] at hc
  have h₁ : Integrable (fun σ => G σ * T σ) μ.toMeasure := integrable (G*T) μ
  have h₂ : Integrable (fun σ => G σ * 𝔼[⇑T | plane k] σ) μ.toMeasure :=
    integrable_condExp.bdd_mul G.continuous.aestronglyMeasurable (.of_forall G.norm_coe_le_norm)
  exact sub_eq_zero.mp ((integral_sub h₁ h₂).symm.trans hc)

private theorem test_eq (h : Determined β μ) :
    (∀ T : C(SpinConfiguration N,ℝ), DependsOn (⇑T) {y : Site | y k ≤ 0} →
      𝔼[⇑T | {y : Site | 0 ≤ y k}] =ᵐ[μ.toMeasure] 𝔼[⇑T | plane k]) ∧
    ∀ G : C(SpinConfiguration N,ℝ), DependsOn (⇑G) {y : Site | 0 ≤ y k} →
      𝔼[⇑G | {y : Site | y k ≤ 0}] =ᵐ[μ.toMeasure] 𝔼[⇑G | plane k] := by
  refine ⟨fun T hT => ?_,fun G hG => ?_⟩
  · refine condExp_eq_of_tests (integrable T μ) integrable_condExp
      (stronglyMeasurable_condExp.mono (observed_mono fun _ hx => ge_of_eq hx)).measurable
      fun G hG => ?_
    simpa only [mul_comm] using centered_eq h hT hG
  · refine condExp_eq_of_tests (integrable G μ) integrable_condExp
      (stronglyMeasurable_condExp.mono (observed_mono fun _ hx => le_of_eq hx)).measurable
      fun T hT => ?_
    exact (centered_eq h hT hG).trans (mean_mul (plane k) (integrable G μ) T)

private theorem extend {A B P : Set Site} (hB : P ⊆ B)
    (h : ∀ T : C(SpinConfiguration N,ℝ), DependsOn (⇑T) B →
      𝔼[⇑T | A] =ᵐ[μ.toMeasure] 𝔼[⇑T | P]) {F : SpinConfiguration N → ℝ}
    (hF : Integrable F μ.toMeasure) (hm : StronglyMeasurable[observed N A] F) :
    𝔼[F | B] =ᵐ[μ.toMeasure] 𝔼[F | P] := by
  refine condExp_eq_of_tests hF integrable_condExp
    (stronglyMeasurable_condExp.mono (observed_mono hB)).measurable fun T hT => ?_
  have h₁ : (∫ σ, T σ * F σ ∂μ.toMeasure) = ∫ σ, 𝔼[⇑T | A] σ * F σ ∂μ.toMeasure :=
    integral_mul_condExp (integrable T μ) hm
      (hF.bdd_mul T.continuous.aestronglyMeasurable (.of_forall T.norm_coe_le_norm))
  simp only [mul_comm (F _)]
  rw [h₁,← mean_mul P hF T]
  refine integral_congr_ae ?_
  filter_upwards [h T hT] with σ hσ
  rw [hσ,mul_comm]

theorem condExp_upper_zero (h : Determined β μ) {F : SpinConfiguration N → ℝ}
    (hF : Integrable F μ.toMeasure)
    (hm : StronglyMeasurable[observed N {y : Site | y k ≤ 0}] F) :
    𝔼[F | {y : Site | 0 ≤ y k}] =ᵐ[μ.toMeasure] 𝔼[F | plane k] :=
  extend (fun _ hx => ge_of_eq hx) (test_eq h).2 hF hm

theorem condExp_lower_zero (h : Determined β μ) {F : SpinConfiguration N → ℝ}
    (hF : Integrable F μ.toMeasure)
    (hm : StronglyMeasurable[observed N {y : Site | 0 ≤ y k}] F) :
    𝔼[F | {y : Site | y k ≤ 0}] =ᵐ[μ.toMeasure] 𝔼[F | plane k] :=
  extend (fun _ hx => le_of_eq hx) (test_eq h).1 hF hm

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Markov
end
