module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Label
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Sector.Visit

/-! Separate a double charge from a remote pinned vertex. Before either is reached, the path can also be used with the vertex deleted. The two error terms keep one genuine mixed three-point function each. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Sector Arrival
open scoped ENNReal

namespace Exterior

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {u r : I → ℝ} {b : I}

theorem at_center (hr : 0 ≤ r) (x y : I) :
    four G x y x x r = r x * response G r x y := by
  rw [four,residual_pair G hr,pairResponse_at_start]

theorem comm (r : I → ℝ) (x v w : I) :
    four G v w x x r = four G w v x x r := by
  unfold four
  rw [add_comm (Pi.single w 1)]

theorem across (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : ∀ j, j ≠ b → u j = 1)
    (x v w : I) (hx : x ≠ b) :
    four G v w x x 1 ≤ four G v w x x u +
      response G 1 w b * four G v b x x 1 + four G b w x x 1 * response G 1 v b := by
  let A (j : I) := j = b ∨ j = x
  let T (j : I) (r : I → ℝ) := ENNReal.ofReal (four G j w x x r)
  let F (j : I) (r : I → ℝ) := ENNReal.ofReal (four G j b x x r)
  let H (j : I) (r : I → ℝ) := ENNReal.ofReal (response G r j b)
  let c := ENNReal.ofReal (response G 1 w b)
  let d := ENNReal.ofReal (four G b w x x 1)
  have ha : A x := .inr rfl
  have hb : A b := .inl rfl
  have hf (j) : Measurable (F j) := (four_continuous ..).measurable.ennreal_ofReal
  have hh (j) : Measurable (H j) := (continuous_response ..).measurable.ennreal_ofReal
  have hm (j) : Measurable (T j) := (four_continuous ..).measurable.ennreal_ofReal
  have hp (j) : Measurable (fun r => T j (u*r)) := (hm j).comp (measurable_const.mul measurable_id)
  have h₀ : (0 : I → ℝ) ≤ 1 := zero_le_one
  have h₁ : enter G 1 v A T ≤ enter G u v A T + c * enter G 1 v A F + d * enter G 1 v A H := by
    have hdel : enter G 1 v A (fun j r => T j (u*r)) ≤ enter G u v A T := by
      refine tsum_le_tsum fun p => arrival_delete G hu hu' _ _ ?_ (hm _)
      exact fun i hi => ht i fun h => p.property.2.1 i hi (.inl h)
    refine le_trans ?_ (add_le_add (add_le_add hdel le_rfl) le_rfl)
    rw [← enter_mul G c hf,← enter_mul G d hh,← enter_add G hp (fun j => (hf j).const_mul c),
      ← enter_add G (F := fun j r => T j (u*r) + c * F j r)
        (fun j => (hp j).add ((hf j).const_mul c)) (fun j => (hh j).const_mul d)]
    refine enter_mono G h₀ ?_
    intro j hj r hr he h
    have he' : r b = 1 := h b hb
    rcases hj with h'|h'
    · subst j
      have hl : four G b w x x r ≤ four G b w x x 1 := residual_mono G he _ _
      refine (ENNReal.ofReal_le_ofReal hl).trans ?_
      unfold H
      rw [response_self G hr,he',ENNReal.ofReal_one,mul_one]
      exact le_add_of_nonneg_left zero_le
    · subst j
      have hrx : r x = 1 := h x ha
      have hvx : (u*r) x = 1 := by rw [Pi.mul_apply,hrx,ht x hx,mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right zero_le)
      unfold T F c
      rw [at_center G hr,at_center G hr,at_center G (mul_nonneg hu hr),
        hrx,hvx,one_mul,one_mul,one_mul,← ENNReal.ofReal_mul (response_nonneg ..),
        ← ENNReal.ofReal_add (response_nonneg ..) (mul_nonneg (response_nonneg ..)
          (response_nonneg ..))]
      apply ENNReal.ofReal_le_ofReal
      have h₂ := Loss.across G hr hu hu' ht (he'.trans_gt one_pos) x w
      rw [he',div_one,add_comm] at h₂
      exact h₂.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (response_mono G he w b) (response_nonneg ..)))
  have h₂ : enter G 1 v A H = ENNReal.ofReal (response G 1 v b) :=
    (visit_self G (b := b) h₀).symm.trans (terminal_visit G h₀ v hb)
  have h₃ := response_nonneg G 1 w b
  have h₄ := four_nonneg G v b x x 1
  have h₅ := four_nonneg G b w x x 1
  have h₆ := response_nonneg G 1 v b
  have h₇ := four_nonneg G v w x x u
  apply (ENNReal.ofReal_le_ofReal_iff
    (add_nonneg (add_nonneg h₇ (mul_nonneg h₃ h₄)) (mul_nonneg h₅ h₆))).mp
  rw [ENNReal.ofReal_add (add_nonneg h₇ (mul_nonneg h₃ h₄)) (mul_nonneg h₅ h₆),
    ENNReal.ofReal_add h₇ (mul_nonneg h₃ h₄),ENNReal.ofReal_mul h₃, ENNReal.ofReal_mul h₅,
    ← four_rejoin G h₀ ha ha, ← four_rejoin G hu ha ha, ← four_rejoin G h₀ (a := v) (b := b) ha ha,
    ← h₂]
  exact h₁

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
