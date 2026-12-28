module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Loss.Route

/-! The possible increase of a dipole upon restoring the field
is bounded by two magnetizations. Split at the first hit of the
terminal or the field, and delete the field in the first case. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal

namespace Loss

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (G : Bridge.Graph I E)
    {q u r : I → ℝ} {b : I} {f : ℝ}

theorem across (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : ∀ i, i ≠ b → u i = 1)
    (hb : 0 < q b) (i j : I) :
    response G q i j ≤ response G q j b / q b * response G q i b + response G (u*q) i j := by
  let A (k : I) := k = b ∨ k = j
  let F (k : I) (s : I → ℝ) := ENNReal.ofReal (response G s k b)
  let H (k : I) (s : I → ℝ) := ENNReal.ofReal (response G s k j)
  have hm (k : I) : Measurable (F k) := (continuous_response G k b).measurable.ennreal_ofReal
  have hh (k : I) : Measurable (H k) := (continuous_response G k j).measurable.ennreal_ofReal
  have h₀ := div_nonneg (response_nonneg G q j b) hb.le
  have h₁ := mul_nonneg h₀ (response_nonneg G q i b)
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg h₁ (response_nonneg ..))).mp
  rw [ENNReal.ofReal_add h₁ (response_nonneg ..),ENNReal.ofReal_mul h₀,
    ← terminal_visit G hq i (show A j from .inr rfl),visit_self G hq,
    ← end_mass G hq i b, ← end_mass G (mul_nonneg hu hq) i j, ← enter_mul G _ hm]
  refine split G (A := (· = b)) (B := (· = j)) hq hu hu' ht hh ?_ ?_
  · rintro k rfl s hs hs' he
    unfold F
    rw [response_self G hs,he, ← ENNReal.ofReal_mul h₀, div_mul_cancel₀ _ hb.ne',
      response_comm G s k j]
    exact ENNReal.ofReal_le_ofReal (response_mono G hs' j k)
  · rintro k rfl hn s hs _ _
    rw [response_self G hs, response_self G (mul_nonneg hu hs),Pi.mul_apply,ht k hn,one_mul]

theorem point (hq : 0 ≤ q) (hu : 0 ≤ u) (hu' : u ≤ 1) (ht : ∀ i, i ≠ b → u i = 1)
    (hb : 0 < q b) (hr : 0 ≤ r) (hR : r ≤ q) (he : r b = q b)
    (i j : I) (hi : response G q i b ≤ f) (hj : response G q j b ≤ f) :
    response G (u*q) i j - response G (u*r) i j ≤
      response G q i j - response G r i j + f^2 / q b := by
  have ha := across G hr hu hu' ht (he.trans_gt hb) i j
  rw [he,div_mul_eq_mul_div] at ha
  have hd := response_mono G (show u*q ≤ q from
    fun k => mul_le_of_le_one_left (hq k) (hu' k)) i j
  have hl := mul_le_mul ((response_mono G hR j b).trans hj) ((response_mono G hR i b).trans hi)
    (response_nonneg ..) ((response_nonneg ..).trans hj)
  rw [sq]
  linarith only [ha,hd,div_le_div_of_nonneg_right hl hb.le]

end Loss
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
