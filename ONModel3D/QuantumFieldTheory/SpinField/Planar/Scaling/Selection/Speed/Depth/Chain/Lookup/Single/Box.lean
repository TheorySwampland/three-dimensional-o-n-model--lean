module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Normalize.Choice
import Mathlib.Tactic.Positivity

/-! A fourth moment of the target controls the cost of changing a
probability table outside a compact box, uniformly in the amplitude. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single

open Critical MeasureTheory Recovery.Layer.Match
open Draw (Stable variation)
open UniqueCFT.Report (Law)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype I] [Fintype A] {H V η a : ℝ}

private theorem point {q ξ : ℝ} (hH : 0 < H) (hq : 0 < q)
    (ha : |a| ≤ H) (hξ : (Fintype.card A:ℝ) * ξ ≤ η/2) (hη : 0 < η)
    {D G : (I → ℝ) → Law A}
    (h : ∀ x, ‖x‖ ≤ H*(1+2/q) → ∀ b, |(D x).mass b - (G x).mass b| ≤ ξ)
    (x : I → ℝ) :
    variation (D (a • x)) (G (a • x)) ≤ η/2 + q*‖x‖^4 := by
  rcases le_total ‖x‖ (1+2/q) with hx|hx
  · have hu : ‖a • x‖ ≤ H*(1+2/q) := by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul ha hx (norm_nonneg _) hH.le
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine (Finset.sum_le_card_nsmul _ _ ξ (fun b _ => h _ hu b)).trans ?_
    rwa [Finset.card_univ,nsmul_eq_mul]
  have h₁ : 1 ≤ ‖x‖ := (le_add_of_nonneg_right (by positivity)).trans hx
  have h₂ : 2/q ≤ ‖x‖^4 :=
    ((le_add_of_nonneg_left zero_le_one).trans hx).trans (le_self_pow₀ h₁ (by decide))
  exact (Normalize.bounded ..).trans (((div_le_iff₀' hq).mp h₂).trans
    (le_add_of_nonneg_left (half_pos hη).le))

theorem compact_cost (A : Type) [Fintype A] (hH : 0 < H) (hV : 0 ≤ V) (hη : 0 < η) :
    ∃ M > (0:ℝ), ∃ ξ > (0:ℝ), ∀ {I : Type} [Fintype I]
      {D G : (I → ℝ) → Law A} {B K : ℝ}, Stable D B → Stable G K →
      (∀ x, ‖x‖ ≤ M → ∀ b, |(D x).mass b - (G x).mass b| ≤ ξ) →
      ∀ {π : State} {X : Ω → I → ℝ} {a : ℝ}, |a| ≤ H → Continuous X →
      (∫ σ, ‖X σ‖^4 ∂π.toMeasure) ≤ V →
      (∫ σ, variation (D (a • X σ)) (G (a • X σ)) ∂π.toMeasure) ≤ η := by
  let q := (η/2)/(V+1)
  have hq : 0 < q := by unfold q; positivity
  obtain ⟨ξ,hξ,he⟩ := Draw.precision A zero_le_one hη
  rw [one_mul] at he
  refine ⟨H*(1+2/q),by positivity,ξ,hξ,?_⟩
  intro I _ D G B K hD hG hc π X a ha hx hv
  have hi : Integrable (fun σ => variation (D (a • X σ)) (G (a • X σ))) π.toMeasure :=
    (continuous_finsetSum _ fun b _ => (((hD.continuous b).comp (hx.const_smul a)).sub
      ((hG.continuous b).comp (hx.const_smul a))).abs).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hj : Integrable (fun σ => q * ‖X σ‖^4) π.toMeasure :=
    ((hx.norm.pow 4).integrable_of_hasCompactSupport (.of_compactSpace _)).const_mul _
  refine (integral_mono hi ((integrable_const _).add hj)
    (fun σ => point hH hq ha he hη hc (X σ))).trans ?_
  rw [integral_add' (integrable_const _) hj,integral_const,probReal_univ,one_smul,integral_const_mul]
  refine (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (hv.trans (le_add_of_nonneg_right zero_le_one)) hq.le).trans_eq ?_)).trans_eq (add_halves η)
  exact div_mul_cancel₀ _ (by positivity : V+1 ≠ 0)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
