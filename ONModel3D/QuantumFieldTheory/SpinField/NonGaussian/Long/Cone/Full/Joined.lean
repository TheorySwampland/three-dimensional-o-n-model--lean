module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Upper

/-! The chains between two equal short legs. They do not depend on the centre. One mark gives the square of the leg potential, and a second mark on the clock window costs its small value there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State Long.Cone.Flow
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {ω κ ζ a b φ : Space → ℝ} {α J j m C : ℝ} {p : Space}

theorem joined_shift (U : Space → ℝ) (α : ℝ) (L : List (Space → ℝ)) (a b : Space → ℝ) (p : Space) :
    joined U α (L.map (shift p)) (shift p a) (shift p b) = joined U α L a b := by
  rw [joined,joined,← List.map_permutations,List.map_map]
  refine congrArg (fun l : List ℝ => α⁻¹ * l.sum) (List.map_congr_left fun L _ => ?_)
  simp only [Function.comp_apply,tail_shift]
  exact integral_sub_right_eq_self (fun x => a x * tail U L b x) p

theorem joined_punch (U : Space → ℝ) (α : ℝ) (L : List (Space → ℝ)) (a b : Space → ℝ) :
    joined (punch U) α L a b = joined U α L a b := by
  simp only [joined,tail_punch]

namespace Core

theorem joined_one (h : Core U) (α : ℝ) (hω : Window ω 1) {s : ℝ} (hκ : Window κ s) :
    joined U α [ω] κ κ = α⁻¹ * ∫ x, ω x * pot U κ x * pot U κ x := by
  rw [joined,perm_one,tail_cons,tail_nil,h.symmetric hκ (h.mark hω hκ)]

theorem joined_two (h : Core U) (α : ℝ) (hω : Window ω 1) (hζ : Window ζ 1) {s : ℝ} (hκ : Window κ s) :
    joined U α [ω,ζ] κ κ = α⁻¹ * (2 * ∫ x, ω x * pot U κ x * chained U ζ (pot U κ) x) := by
  have hwκ := h.mark hω hκ
  have hzκ := h.mark hζ hκ
  rw [joined,perm_two]
  simp only [tail_cons,tail_nil]
  rw [h.symmetric hκ (h.mark hω hzκ),h.symmetric hκ (h.mark hζ hwκ)]
  have e₁ : ∫ x, ω x * pot U (fun y => ζ y * pot U κ y) x * pot U κ x =
      ∫ x, ω x * pot U κ x * chained U ζ (pot U κ) x :=
    integral_congr_ae (.of_forall fun x => mul_right_comm ..)
  have e₂ : ∫ x, ζ x * pot U (fun y => ω y * pot U κ y) x * pot U κ x =
      ∫ x, ω x * pot U κ x * chained U ζ (pot U κ) x := by
    rw [chained,← h.symmetric hzκ hwκ]
    exact integral_congr_ae (.of_forall fun x => mul_right_comm ..)
  rw [e₁,e₂,two_mul]

theorem joined_upper (h : Core U) (hα : 0 < α) (hω : Window ω 1) {s : ℝ} (hκ : Window κ s)
    (hJ : ∀ y, ω y ≠ 0 → pot U κ y ≤ J) (hJ₀ : 0 ≤ J) : joined U α [ω] κ κ ≤ α⁻¹ * (J^2 * ∫ x, ω x) := by
  rw [h.joined_one α hω hκ,← integral_const_mul (J^2)]
  refine mul_le_mul_of_nonneg_left (integral_mono ?_ (hω.integrable.const_mul _) fun x => ?_) (inv_nonneg.mpr hα.le)
  · exact (times (h.mark hω hκ) (h.pot_continuous hκ) (h.pot_nonneg hκ.nonneg)).integrable
  · change ω x * pot U κ x * pot U κ x ≤ J^2 * ω x
    by_cases h0 : ω x = 0
    · rw [h0,zero_mul,zero_mul,mul_zero]
    have h₁ := mul_le_mul (hJ x h0) (hJ x h0) (h.pot_nonneg hκ.nonneg x) hJ₀
    have h₂ := mul_le_mul_of_nonneg_left h₁ (hω.nonneg x)
    linarith only [h₂]

theorem joined_lower (h : Core U) (hα : 0 < α) (hω : Window ω 1) {s : ℝ} (hκ : Window κ s) (hj₀ : 0 ≤ j)
    (hj : ∀ y, ω y ≠ 0 → j ≤ pot U κ y) : α⁻¹ * (j^2 * ∫ x, ω x) ≤ joined U α [ω] κ κ := by
  rw [h.joined_one α hω hκ,← integral_const_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono (hω.integrable.const_mul _) ?_ fun x => ?_) (inv_nonneg.mpr hα.le)
  · exact (times (h.mark hω hκ) (h.pot_continuous hκ) (h.pot_nonneg hκ.nonneg)).integrable
  · change j^2 * ω x ≤ ω x * pot U κ x * pot U κ x
    by_cases h0 : ω x = 0
    · rw [h0,zero_mul,zero_mul,mul_zero]
    have h₁ := mul_le_mul (hj x h0) (hj x h0) hj₀ (h.pot_nonneg hκ.nonneg x)
    have h₂ := mul_le_mul_of_nonneg_left h₁ (hω.nonneg x)
    linarith only [h₂]

theorem joined_small (h : Core U) (hα : 0 < α) (hω : Window ω 1) (hζ : Window ζ 1) {s : ℝ} (hκ : Window κ s)
    (hJ : ∀ y, ω y ≠ 0 → pot U κ y ≤ J) (hJ₀ : 0 ≤ J) (hm : 0 ≤ m) (hs : ∀ y, ζ y ≠ 0 → pot U κ y ≤ m)
    (hb : ∀ y, ‖y‖ ≤ 1 → pot U ζ y ≤ C) :
    joined U α [ω,ζ] κ κ ≤ α⁻¹ * (2 * (J*(m*C) * ∫ x, ω x)) := by
  have hc := h.pot_continuous hκ
  have hn := h.pot_nonneg hκ.nonneg
  rw [h.joined_two α hω hζ hκ,← integral_const_mul (J*(m*C))]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (integral_mono ?_ (hω.integrable.const_mul _)
    fun x => ?_) zero_le_two) (inv_nonneg.mpr hα.le)
  · exact (times (h.mark hω hκ) (h.chained_continuous hζ hc hn) (h.chained_nonneg hζ hc hn)).integrable
  · change ω x * pot U κ x * chained U ζ (pot U κ) x ≤ J*(m*C) * ω x
    by_cases h0 : ω x = 0
    · rw [h0,zero_mul,zero_mul,mul_zero]
    have hx : ‖x‖ ≤ 1 := by
      by_contra! hh
      exact h0 (hω.outside x hh)
    have h₀ : chained U ζ (pot U κ) x ≤ m*C :=
      (h.chained_le hζ hc hn hs x).trans (mul_le_mul_of_nonneg_left (hb x hx) hm)
    have h₁ := mul_le_mul (hJ x h0) h₀ (h.chained_nonneg hζ hc hn x) hJ₀
    have h₂ := mul_le_mul_of_nonneg_left h₁ (hω.nonneg x)
    linarith only [h₂]

end Core

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
