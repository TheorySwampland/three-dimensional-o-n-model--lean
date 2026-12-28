module

public import ONModel3D.StatisticalMechanics.Cylinder.Radial.Control
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Source
import Mathlib.Tactic

/-! Conditional and residual variance estimates at the volume-times-width scale imply the inverse-square variance bound for the intensive quantity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial

open MeasureTheory Finset
open scoped InnerProductSpace

open ProbabilityTheory
open PhaseDiagram (PeriodicConfig)
open FixedCenter.Large (prismMap)
open Cylinder.Sign (Space period)

theorem split_variance {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F D : Ω → ℝ} (hF : Continuous F) (hD : Continuous D) {a b : ℝ}
    (ha : (∫ σ, (D σ - F σ)^2 ∂μ) ≤ a) (hb : variance F μ ≤ b) :
    variance D μ ≤ 2 * (a + b) := by
  let c := ∫ σ, F σ ∂μ
  have hi : Integrable (fun σ => (D σ - F σ)^2) μ :=
    ((hD.sub hF).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => (F σ - c)^2) μ :=
    ((hF.sub continuous_const).pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← variance_sub_const hD.aestronglyMeasurable c]
  refine (variance_le_expectation_sq ((hD.sub continuous_const).aestronglyMeasurable)).trans ?_
  refine (integral_mono_of_nonneg (.of_forall fun _ => sq_nonneg _)
    ((hi.fun_add hj).const_mul 2) (.of_forall fun σ => ?_)).trans ?_
  · change (D σ - c)^2 ≤ 2 * ((D σ - F σ)^2 + (F σ - c)^2)
    nlinarith [sq_nonneg (D σ - F σ - (F σ - c))]
  · rw [integral_const_mul, integral_add hi hj]
    rw [variance_eq_integral hF.measurable.aemeasurable] at hb
    exact mul_le_mul_of_nonneg_left (add_le_add ha hb) zero_le_two

variable {N L : ℕ+} {r : ℕ} [NeZero r] {β h H K B : ℝ}

def strength (N : ℕ+) (A C : ℝ) := 2 * (A + N.val * C)

theorem reduced {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (h : variance extensive (law N β (period r L) H) ≤
      2 * (A * Fintype.card (Space r L) + N.val *
        (C * Fintype.card (Space r L) * L.val))) :
    spread N β (period r L) H ≤ strength N A C / L.val ^ 2 := by
  let μ := law N β (period r L) H
  let V := (Fintype.card (Space r L) : ℝ)
  have hv : 0 < V := by unfold V; positivity
  have hl := Shape.width_pos L
  have hl' : 1 ≤ (L.val:ℝ) := by exact_mod_cast L.pos
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast NeZero.pos r
  have hq : (L.val:ℝ)^3 ≤ V := by
    unfold V Space
    rw [Shape.card_period]
    exact le_mul_of_one_le_left (by positivity) hr'
  have he : variance extensive μ = V ^ 2 * spread N β (period r L) H := by
    unfold extensive
    rw [variance_const_mul, variance_eq_integral (continuous_square N _).measurable.aemeasurable]
    rfl
  change variance extensive μ ≤ _ at h
  rw [he] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hv)
  refine h.trans ?_

  change 2 * (A * V + N.val * (C * V * L.val)) ≤ _
  rw [strength, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  have h1 : A * V * (L.val:ℝ)^2 ≤ A * V * V :=
    mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hl' (by decide : 2 ≤ 3)).trans hq)
      (by positivity)
  have h2 := mul_le_mul_of_nonneg_left hq
    (by positivity : (0:ℝ) ≤ (N.val:ℝ)*C*V)
  linarith only [h1,h2]


end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Radial
end
