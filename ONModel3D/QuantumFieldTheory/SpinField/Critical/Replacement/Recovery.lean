module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Preserve
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Sign recovery on a Gibbs state absolutely continuous with respect
to a stationary Gibbs state. Different states may have different
stationary reference laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

def Controlled (β : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  IsGibbsState β ν ∧ ∃ μ : ProbabilityMeasure (SpinConfiguration N),
    IsTranslationInvariant μ ∧ IsGibbsState β μ ∧ ν.toMeasure ≪ μ.toMeasure

theorem Controlled.of_stationary (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) :
    Controlled β μ := ⟨hg,μ,ht,hg,Measure.AbsolutelyContinuous.rfl⟩

theorem Controlled.rotate (hν : Controlled β ν) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) :
    Controlled β (rotateLaw U ν) := by
  obtain ⟨hg,μ,ht,hμ,hd⟩ := hν
  exact ⟨gibbs_rotate U hg,rotateLaw U μ,stationary_rotate U ht,gibbs_rotate U hμ,
    hd.map (rotateConfig U).measurable⟩

theorem Controlled.tendsto_update (hν : Controlled β ν) (hβ : 0 ≤ β)
    (hm : spontaneousMagnetization N β = 0) (u : Spin N)
    {F : C(Pattern N S,ℝ)} {L : ℝ≥0} (hf : LipschitzWith L F) :
    ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => update u β Λ (observe F) σ) atTop
      (𝓝 (∫ τ, observe F τ ∂(limitLaw u β σ).toMeasure)) := by
  obtain ⟨_,μ,ht,hμ,hd⟩ := hν
  filter_upwards [tendsto_height u hβ hm ht hμ hd S] with σ hσ
  have hx := hσ.const_mul (2 * (L:ℝ))
  rw [mul_zero] at hx
  have hr : Tendsto (fun Λ => update u β Λ (observe F) σ - plus u β Λ (observe F) σ)
      atTop (𝓝 0) := squeeze_zero_norm (fun Λ => by
        rw [Real.norm_eq_abs]; exact update_bound u hβ Λ hf σ) hx
  simpa only [sub_add_cancel,zero_add] using
    hr.add (tendsto_plus u hβ σ (observe F).continuous)

theorem Controlled.recover (hν : Controlled β ν) (hβ : 0 ≤ β)
    (hm : spontaneousMagnetization N β = 0) (u : Spin N) :
    replacement u hβ ν = ν := by
  apply Sign.ext_of_lipschitz
  intro S F L hf
  let G := observe F
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := ν.toMeasure)
    (F := fun Λ => update u β Λ G)
    (f := fun σ => ∫ τ, G τ ∂(limitLaw u β σ).toMeasure) (fun _ => ‖G‖)
    (Eventually.of_forall fun Λ => (continuous_update u β Λ G.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun Λ => Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs]; exact abs_update_le u β Λ σ G)
    (integrable_const _) (hν.tendsto_update hβ hm u hf)
  rw [readings,integral_replacement u hβ ν (observe F).continuous]
  exact tendsto_nhds_unique hi (tendsto_const_nhds.congr'
    (Eventually.of_forall fun Λ => (integral_update hν.1 u Λ G.continuous).symm))

theorem Controlled.integral (hν : Controlled β ν) (hβ : 0 ≤ β)
    (hm : spontaneousMagnetization N β = 0) (u : Spin N)
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, ∫ τ, F τ ∂(limitLaw u β σ).toMeasure ∂ν.toMeasure := by
  rw [← integral_replacement u hβ ν hc,hν.recover hβ hm u]

theorem equal_of_positive (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (hμ : Controlled β μ) (hν : Controlled β ν)
    (he : μ.map (positive u) = ν.map (positive u)) : μ = ν := by
  rw [← hμ.recover hβ.le hm u,← hν.recover hβ.le hm u]
  apply ProbabilityMeasure.toMeasure_injective
  apply Measure.ext
  intro E hE
  have hm' := measurable_event u hβ.le E hE
  have h (ρ : ProbabilityMeasure (SpinConfiguration N)) :
      (replacement u hβ.le ρ).toMeasure E =
        ∫⁻ σ, (limitLaw u β σ).toMeasure E ∂(ρ.map (positive u)).toMeasure := by
    rw [replacement,mixture_apply _ _ hE,ProbabilityMeasure.toMeasure_map,
      lintegral_map hm' (continuous_positive u).measurable]
    simp only [limitLaw_positive]
  rw [h,h,he]

theorem Controlled.reflection (hν : Controlled β ν) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) (u : Spin N) :
    rotateLaw (Sign.mirror u) ν = ν := by
  apply equal_of_positive (u := u) hβ hm (hν.rotate _) hν
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rotateLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_positive u).measurable (rotateConfig _).measurable]
  exact congrArg (fun f => ν.toMeasure.map f) (funext (positive_mirror u))

theorem mirror_of_dominated (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (hν : IsGibbsState β ν)
    (hd : ν.toMeasure ≪ μ.toMeasure) (u : Spin N) : rotateLaw (Sign.mirror u) ν = ν :=
  Controlled.reflection ⟨hν,μ,ht,hg,hd⟩ hβ hm u

theorem mirror (hβ : 0 < β) (hm : spontaneousMagnetization N β = 0)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ) (u : Spin N) :
    rotateLaw (Sign.mirror u) μ = μ :=
  (Controlled.of_stationary ht hg).reflection hβ hm u

theorem Controlled.isotropic (hν : Controlled β ν) (hβ : 0 < β)
    (hm : spontaneousMagnetization N β = 0) : IsIsotropic ν :=
  Sign.isotropic_of_mirror (hν.reflection hβ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
