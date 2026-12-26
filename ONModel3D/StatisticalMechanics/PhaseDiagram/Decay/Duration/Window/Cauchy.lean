module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Window.Null

/-! Cauchy for a family of pairs of windows. The second square can be controlled by a
single signed window, with all other marks left in place. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration

open Filter MeasureTheory
open Selector
open Selector.Circle
open scoped Classical Topology


open Finset

variable {α ι : Type} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
  [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {F G : α → ℂ}

theorem square_integrable (h : Continuous F) :
    Integrable (fun x => ‖F x‖ ^ 2) μ :=
  (h.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)

theorem square_choice (μ : Measure α) [IsFiniteMeasure μ] (hF : Continuous F) (hG : Continuous G) :
    ∃ b : ℝ, |b| ≤ 1 ∧
      (∫ x, ‖F x‖ ^ 2 ∂μ) + (∫ x, ‖G x‖ ^ 2 ∂μ) ≤ ∫ x, ‖F x + (b : ℂ) * G x‖ ^ 2 ∂μ := by
  have he : (∫ x, ‖F x + G x‖ ^ 2 ∂μ) + (∫ x, ‖F x - G x‖ ^ 2 ∂μ) =
      2 * ((∫ x, ‖F x‖ ^ 2 ∂μ) + (∫ x, ‖G x‖ ^ 2 ∂μ)) := by
    have h₁ : Continuous fun x => F x + G x := hF.add hG
    have h₂ : Continuous fun x => F x - G x := hF.sub hG
    rw [← integral_add (square_integrable h₁) (square_integrable h₂),
      ← integral_add (square_integrable hF) (square_integrable hG), ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => parallelogram_law_with_norm ℂ (F x) (G x))
  rcases le_total (∫ x, ‖F x + G x‖ ^ 2 ∂μ) (∫ x, ‖F x - G x‖ ^ 2 ∂μ) with h | h
  · refine ⟨-1, by norm_num, ?_⟩
    simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul, ← sub_eq_add_neg]
    linarith
  · refine ⟨1, by norm_num, ?_⟩
    simp only [Complex.ofReal_one, one_mul]
    linarith

theorem square_signs (μ : Measure α) [IsFiniteMeasure μ] (T : Finset ι)
    {Z : ι → α → ℂ} (hZ : ∀ t, Continuous (Z t)) :
    ∃ b : ι → ℝ, (∀ t, |b t| ≤ 1) ∧ (∑ t ∈ T, ∫ x, ‖Z t x‖ ^ 2 ∂μ) ≤
      ∫ x, ‖∑ t ∈ T, (b t : ℂ) * Z t x‖ ^ 2 ∂μ := by
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert k T hk ih =>
    obtain ⟨b, hb, hu⟩ := ih
    obtain ⟨w, hw, h⟩ := square_choice μ (continuous_finsetSum T
      fun t _ => (continuous_const (y := (b t : ℂ))).mul (hZ t)) (hZ k)
    refine ⟨Function.update b k w, fun t => ?_, ?_⟩
    · by_cases ht : t = k
      · simpa [ht] using hw
      · rw [Function.update_of_ne ht]; exact hb _
    · rw [sum_insert hk, add_comm]
      refine (add_le_add_left hu _).trans (h.trans_eq ?_)
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Pi.mul_apply, sum_insert hk, Function.update_self]
      rw [add_comm]
      rw [sum_congr (s₁ := T) (s₂ := T) (f := fun t => (Function.update b k w t : ℂ) * Z t x)
        (g := fun t => (b t : ℂ) * Z t x) rfl fun t ht =>
          by rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hk)]]

theorem integral_product_cap (hF : Continuous F) (hG : Continuous G) {δ : ℝ} (hδ : 0 < δ) :
    (∫ x, F x * G x ∂μ).re ≤
      δ⁻¹ * (∫ x, ‖F x‖ ^ 2 ∂μ) + δ * ∫ x, ‖G x‖ ^ 2 ∂μ := by
  refine ((Complex.re_le_norm _).trans (norm_integral_le_integral_norm _)).trans ?_
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add ((square_integrable hF).const_mul _) ((square_integrable hG).const_mul _)]
  refine integral_mono ((hF.mul hG).norm.integrable_of_hasCompactSupport (.of_compactSpace _))
    (((square_integrable hF).const_mul _).add ((square_integrable hG).const_mul _)) fun x => ?_
  simp only [norm_mul]
  apply le_of_mul_le_mul_left _ hδ
  rw [mul_add, mul_inv_cancel_left₀ hδ.ne']
  nlinarith [sq_nonneg (‖F x‖ - δ * ‖G x‖)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration
end
