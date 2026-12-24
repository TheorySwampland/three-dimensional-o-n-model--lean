module

public import ONModel3D.StatisticalMechanics.ExternalField.Recovery.Height
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A Gibbs law in the field is recovered from its environment, the
configuration with the signs along one transverse axis removed. The
reference state is stationary, the other law need not be. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery

open Filter MeasureTheory PhaseDiagram
open QuantumFieldTheory.SpinField QuantumFieldTheory.SpinField.Critical.Replacement
open scoped InnerProductSpace Topology NNReal

variable {N : ℕ+} {β h : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- Vanishing heights identify the signs with their positive-boundary law. -/
theorem replacement_eq (hβ : 0 ≤ β) {e u : Spin N} (hν : IsFieldGibbs β e h ν)
    (hu : ⟪e.val,u.val⟫_ℝ = 0)
    (hz : ∀ S : Finset Site, ∀ᵐ σ ∂ν.toMeasure,
      (∫ τ, observe (Sign.heightSum u S) τ ∂(limitLaw u β σ).toMeasure) = 0) :
    replacement u hβ ν = ν := by
  apply Sign.ext_of_lipschitz
  intro S F L hf
  let G := observe F
  have ha : ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => update u β Λ G σ) atTop
      (𝓝 (∫ τ, G τ ∂(limitLaw u β σ).toMeasure)) := by
    filter_upwards [hz S] with σ hσ
    have hx := (tendsto_plus u hβ σ (observe (Sign.heightSum u S)).continuous).const_mul (2 * (L:ℝ))
    rw [hσ,mul_zero] at hx
    have hr : Tendsto (fun Λ => update u β Λ G σ - plus u β Λ G σ) atTop (𝓝 0) :=
      squeeze_zero_norm (fun Λ => by rw [Real.norm_eq_abs]; exact update_bound u hβ Λ hf σ) hx
    simpa only [sub_add_cancel,zero_add] using hr.add (tendsto_plus u hβ σ G.continuous)
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := ν.toMeasure)
    (F := fun Λ => update u β Λ G)
    (f := fun σ => ∫ τ, G τ ∂(limitLaw u β σ).toMeasure) (fun _ => ‖G‖)
    (Eventually.of_forall fun Λ => (continuous_update u β Λ G.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun Λ => Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs]; exact abs_update_le u β Λ σ G)
    (integrable_const _) ha
  rw [readings,integral_replacement u hβ ν G.continuous]
  exact tendsto_nhds_unique hi (tendsto_const_nhds.congr'
    (Eventually.of_forall fun Λ => (integral_sign_update hν hu Λ G.continuous).symm))

theorem replacement_positive (hβ : 0 ≤ β) (u : Spin N)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    replacement u hβ (μ.map (positive u)) = replacement u hβ μ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext E hE
  rw [replacement,replacement,mixture_apply _ _ hE,mixture_apply _ _ hE,
    ProbabilityMeasure.toMeasure_map,lintegral_map (measurable_event u hβ E hE)
      (continuous_positive u).measurable]
  simp only [limitLaw_positive]

theorem eq_of_positive_axis (hβ : 0 ≤ β) (hh : 0 < h) {e u : Spin N}
    (hu : ⟪e.val,u.val⟫_ℝ = 0) (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β e h μ)
    (hν : IsFieldGibbs β e h ν) (hp : ν.map (positive u) = μ.map (positive u)) : ν = μ := by
  have hz (S : Finset Site) := ae_height_zero hβ hh ht hμ hu S
  rw [← replacement_eq hβ hν hu fun S => ae_height_transfer hβ S hp (hz S),
    ← replacement_eq hβ hμ hu hz,← replacement_positive hβ u ν,hp,replacement_positive]

/-- The coordinate version used for windows in the components other than `a`. -/
theorem eq_of_positive (hβ : 0 < β) (hh : 0 < h) {a e : Fin N} (hae : a ≠ e)
    (ht : IsTranslationInvariant μ) (hμ : IsFieldGibbs β (unit e) h μ)
    (hν : IsFieldGibbs β (unit e) h ν)
    (hp : ν.map (Critical.Replacement.positive (unit a)) =
      μ.map (Critical.Replacement.positive (unit a))) : ν = μ := by
  refine eq_of_positive_axis hβ.le hh (e := unit e) (u := unit a) ?_ ht hμ hν hp
  simp [unit,EuclideanSpace.inner_single_left,hae.symm]

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
end
