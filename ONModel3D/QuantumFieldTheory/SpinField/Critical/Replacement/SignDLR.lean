module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.SignKernel

/-! Restricting a vector-spin Gibbs update to the sign in one
direction. The sign average is taken inside the original finite
Gibbs integral, so no choice of conditional distributions is needed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Sign
open scoped Topology InnerProductSpace NNReal

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}
  {Λ Ω S : Finset Site} {u : Spin N} {σ τ : SpinConfiguration N}

open Pressure (energy weight_energy)

theorem factor_energy (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    factor u β σ b = Real.exp (β * energy N (incidentBonds Λ) (assign u σ b)) :=
  weight_energy _ _ _ _

theorem assign_twice (u : Spin N) (σ : SpinConfiguration N) (b c : Assignment Λ) :
    assign u (assign u σ b) c = assign u σ c := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [assign_in _ _ _ hx,assign_in _ σ c hx,assign_in _ σ b hx,upper_sign]
  · rw [assign_out _ _ _ hx,assign_out _ _ _ hx,assign_out _ _ _ hx]

theorem factor_assign (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b c : Assignment Λ) :
    factor u β (assign u σ b) c = factor u β σ c := by
  rw [factor_energy,assign_twice,factor_energy]

theorem mass_assign (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (b : Assignment Λ) :
    mass u β Λ (assign u σ b) = mass u β Λ σ := by
  simp only [mass,factor_assign]

theorem update_assign (u : Spin N) (β : ℝ) (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N)
    (b : Assignment Λ) : update u β Λ F (assign u σ b) = update u β Λ F σ := by
  simp only [update_quotient,assign_twice,factor_assign,mass_assign]

theorem assign_fill (u : Spin N) (σ : SpinConfiguration N) (η : Pattern N Λ) (b : Assignment Λ) :
    assign u (fillRegion Λ σ η) b = fillRegion Λ σ (signs u η b) := by
  unfold assign
  rw [fill_twice]
  have he : (fun i : ↥Λ => fillRegion Λ σ η i.val) = η := funext fun i => dite_eq_left i.property
  rw [he]

theorem factor_fill (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (η : Pattern N Λ)
    (b : Assignment Λ) :
    factor u β (fillRegion Λ σ η) b = weight β Λ (fun x => (σ x).val) (signs u η b) := by
  rw [factor_energy,assign_fill,weight_energy]

theorem sum_update (u : Spin N) (β : ℝ) (σ : SpinConfiguration N) (η : Pattern N Λ)
    (F : SpinConfiguration N → ℝ) :
    (∑ b, update u β Λ F (fillRegion Λ σ (signs u η b)) *
      weight β Λ (fun x => (σ x).val) (signs u η b)) =
    (∑ b, F (fillRegion Λ σ (signs u η b)) * weight β Λ (fun x => (σ x).val) (signs u η b)) := by
  simp only [← assign_fill,← factor_fill,update_assign,← Finset.mul_sum]
  rw [update_quotient]
  exact div_mul_cancel₀ _ (mass_pos u β Λ _).ne'

theorem resample_update (u : Spin N) (β : ℝ) (Λ : Finset Site)
    (F : C(SpinConfiguration N,ℝ)) (σ : SpinConfiguration N) :
    resample β Λ ⟨update u β Λ F,continuous_update u β Λ F.continuous⟩ σ =
      resample β Λ F σ := by
  let w := weight β Λ (fun x => (σ x).val)
  let A (η) := update u β Λ F (fillRegion Λ σ η) * w η
  let B (η) := F (fillRegion Λ σ η) * w η
  have ha : Continuous A := ((continuous_update u β Λ F.continuous).comp
    (continuous_fill Λ σ)).mul (continuous_weight _ _ _)
  have hb : Continuous B := (F.continuous.comp (continuous_fill Λ σ)).mul (continuous_weight _ _ _)
  have he : (∫ η, A η ∂reference N Λ) = ∫ η, B η ∂reference N Λ := by
    have hp : 0 < (Fintype.card (Assignment Λ) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    apply mul_left_cancel₀ hp.ne'
    rw [← integral_sum_signs u ha,← integral_sum_signs u hb]
    exact integral_congr_ae (Eventually.of_forall fun η => sum_update u β σ η F)
  exact congrArg (· / ∫ η, w η ∂reference N Λ) he

theorem integral_update (hg : IsGibbsState β μ) (u : Spin N) (Λ : Finset Site)
    {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ σ, update u β Λ F σ ∂μ.toMeasure) = ∫ σ, F σ ∂μ.toMeasure := by
  let f : C(SpinConfiguration N,ℝ) := ⟨F,hc⟩
  let g : C(SpinConfiguration N,ℝ) := ⟨update u β Λ f,continuous_update u β Λ f.continuous⟩
  change (∫ σ, g σ ∂μ.toMeasure) = ∫ σ, f σ ∂μ.toMeasure
  rw [integral_update_of_gibbs hg Λ (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_update_of_gibbs hg Λ (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  simp only [integral_updateLaw]
  exact integral_congr_ae (Eventually.of_forall fun σ => resample_update u β Λ f σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
end
