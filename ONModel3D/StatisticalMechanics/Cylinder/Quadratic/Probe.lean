module

public import ONModel3D.StatisticalMechanics.Cylinder.Quadratic.Positive
import Mathlib.Tactic

/-! A linear combination of the first two harmonics separates the bad
block event from every translation-invariant infinite-volume Gibbs state. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic

open MeasureTheory Filter PhaseDiagram
open High (Torus)
open Typical (cube)
open Selected (Size)

variable {N L a b d : ℕ+} {β h ε : ℝ} {P n : ℕ}

def probe (j : Fin N) (θ : ℝ) : C(Spin N, ℝ) :=
  ⟨fun x => x.val 0 - θ * Q j x, by
    have hc : Continuous (fun x : Spin N => x.val 0) :=
      (EuclideanSpace.proj (0 : Fin N)).continuous.comp continuous_subtypeVal
    exact hc.sub ((continuous_Q j).const_mul θ)⟩

def Below (β : ℝ) (F : C(Spin N, ℝ)) (u : ℝ) : Prop :=
  ∀ ν : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant ν →
    IsGibbsState β ν → (∫ σ, F (σ 0) ∂ν.toMeasure) ≤ u

theorem probe_mean (j : Fin N) (θ : ℝ) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    (∫ σ, probe j θ (σ 0) ∂ν.toMeasure) =
      magnetization ν 0 - θ * ∫ σ, Q j (σ 0) ∂ν.toMeasure := by
  have hx : Continuous (fun σ : SpinConfiguration N => (σ 0).val 0) :=
    (EuclideanSpace.proj (0 : Fin N)).continuous.comp (continuous_spin N 0)
  have hq : Continuous (fun σ : SpinConfiguration N => θ * Q j (σ 0)) :=
    ((continuous_Q j).comp (continuous_apply (0 : Site))).const_mul θ
  rw [magnetization_apply, ← integral_const_mul, ← integral_sub
    (hx.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hq.integrable_of_hasCompactSupport (.of_compactSpace _))]
  rfl

theorem separator (hβ : 0 < β) (hm : 0 < spontaneousMagnetization N β)
    (j : Fin N) (hj : j ≠ 0) : ∃ q θ : ℝ, 0 < q ∧ 0 < θ ∧
      Below β (probe j θ) (spontaneousMagnetization N β - 4 * θ * q) := by
  let q := spontaneousMagnetization N β ^ 4 / 8
  have hq : 0 < q := by positivity
  have hq' : 4 * q < spontaneousMagnetization N β ^ 4 := by
    unfold q
    linarith only [pow_pos hm 4]
  obtain ⟨δ, hδ, hgap⟩ := strict_gap hβ hm j hj hq'
  let Y : C(SpinConfiguration N, ℝ) := ⟨_, (continuous_Q j).comp (continuous_apply 0)⟩
  let θ := δ / (4*q + ‖Y‖)
  have hθ : 0 < θ := by positivity
  refine ⟨q, θ, hq, hθ, fun ν ht hg => ?_⟩
  rw [probe_mean]
  rcases le_total (∫ σ, Q j (σ 0) ∂ν.toMeasure) (4*q) with h | h
  · have hn : -(∫ σ, Q j (σ 0) ∂ν.toMeasure) ≤ ‖Y‖ :=
      (neg_le_abs _).trans (integral_bound ν Y)
    have he : θ * (4*q + ‖Y‖) = δ := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hgap ν ht hg h, mul_le_mul_of_nonneg_left hn hθ.le]
  · linarith only [coord_bound ht hg, mul_le_mul_of_nonneg_left h hθ.le]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Quadratic
end
