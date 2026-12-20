module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Circle.Disintegration

/-! Consistency of nested conditional circle updates for one common
projection. The outside of the smaller region need not be aligned. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record)

variable {N : ℕ+} {i j : Fin N} {D Λ J : Finset Site} {F : SpinConfiguration N → ℝ}

theorem circleIntegral_fixed (h : i ≠ j) (β : ℝ) (D : Finset Site) (U : Record i j)
    (τ : SpinConfiguration N) (F : SpinConfiguration N → ℝ) :
    circleIntegral h β τ (inside D U) (fun ξ => regenerate h β D U ξ F) =
      circleIntegral h β τ (inside D U) F := by
  refine Eq.trans ?_ (circleIntegral_regenerate h β τ (inside D U) F)
  unfold circleIntegral
  apply integral_congr_ae
  filter_upwards with z
  simp only [regenerate,inside_updateSample]

theorem circleIntegral_put (h : i ≠ j) (β : ℝ) (hs : D ⊆ Λ) (U : Record i j)
    (τ : SpinConfiguration N) (u : ↥Λ → Circle) (F : SpinConfiguration N → ℝ) :
    (∫ v, F (updateSample h τ (inside Λ U) (put hs u v)) *
      weight β Λ (fun x => (τ x).val) (Charge.joined (↥Λ) h (inside Λ U,put hs u v))
        ∂XY.product (↥D)) =
      circleExterior β D Λ (updateSample h τ (inside Λ U) u) *
        circleIntegral h β (updateSample h τ (inside Λ U) u) (inside D U) F := by
  simp only [circleIntegral,updateSample_put,circleWeight_put,
    mul_left_comm (F _) (circleExterior _ _ _ _),integral_const_mul]

theorem regenerate_nested (h : i ≠ j) (β : ℝ) (hs : D ⊆ Λ) (U : Record i j)
    (τ : SpinConfiguration N) (hf : Continuous F) :
    regenerate h β Λ U τ (fun ξ => regenerate h β D U ξ F) =
      regenerate h β Λ U τ F := by
  have hc := continuous_updateSample h τ (inside Λ U)
  have hw := continuous_circleWeight h β τ (inside Λ U)
  apply congrArg (· / circleZ h β τ (inside Λ U))
  unfold circleIntegral
  refine circle_integral_congr hs (((continuous_regenerate_at h β D U hf).comp hc).mul hw)
    ((hf.comp hc).mul hw) ?_
  intro u
  rw [circleIntegral_put h β hs U τ u (fun ξ => regenerate h β D U ξ F),
    circleIntegral_put h β hs U τ u F,circleIntegral_fixed]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
