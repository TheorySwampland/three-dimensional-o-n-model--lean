module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Dyadic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The subcritical inverse moment and the truncated first inverse moment
of the four-axis radius. A monotone weight only reduces the normalized
contribution from small radii, as in `centerstep/rate.md`. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Filter MeasureTheory Set

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem opposed {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hi : Integrable (fun x => f x * g x) μ)
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (f x - f y) * (g x - g y) ≤ 0) :
    (∫ x, f x * g x ∂μ) ≤ (∫ x, f x ∂μ) * ∫ x, g x ∂μ := by
  have hp : ∀ᵐ x ∂μ, f x * g x + (∫ y, f y * g y ∂μ) ≤
      f x * (∫ y, g y ∂μ) + (∫ y, f y ∂μ) * g x := by
    filter_upwards [h] with x hx
    have he := integral_mono_ae ((integrable_const (f x * g x)).add hi)
      ((hg.const_mul (f x)).add (hf.mul_const (g x))) (hx.mono fun y hy =>
        show f x * g x + f y * g y ≤ f x * g y + f y * g x by linarith only [hy])
    simp only [Pi.add_apply] at he
    rw [integral_add (integrable_const _) hi, integral_const, probReal_univ, one_smul,
      integral_add (hg.const_mul _) (hf.mul_const _), integral_const_mul, integral_mul_const] at he
    exact he
  have he := integral_mono_ae (hi.add (integrable_const _)) ((hf.mul_const _).add (hg.const_mul _)) hp
  simp only [Pi.add_apply] at he
  rw [integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul,
    integral_add (hf.mul_const _) (hg.const_mul _), integral_mul_const, integral_const_mul] at he
  linarith only [he]

def low (r t : ℝ) : ℝ := if t < r then t⁻¹ else 0

theorem low_nonneg (r : ℝ) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ low r t := by
  unfold low
  split <;> positivity

theorem low_anti (r : ℝ) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) : low r t ≤ low r s := by
  by_cases ht : t < r
  · simp only [low, ite_eq_left ht, ite_eq_left (hst.trans_lt ht)]
    exact inv_anti₀ hs hst
  rw [show low r t = 0 from ite_eq_right ht]
  exact low_nonneg r hs.le

def inverseFactor (C l : ℝ) := (C * (1/2 : ℝ) ^ (-l)) * (2:ℝ) ^ (2-l) *
  (1 - (1/2 : ℝ) ^ (2-l))⁻¹

theorem inverseFactor_pos {C l : ℝ} (hC : 0 < C) (hl : l < 2) : 0 < inverseFactor C l := by
  have ht : 0 < 1 - (1/2 : ℝ) ^ (2-l) :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) (sub_pos.mpr hl))
  unfold inverseFactor
  exact mul_pos (by positivity) (inv_pos.mpr ht)

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω] {m : ℕ} {C l r : ℝ}
  {X : Ω → ℝ} (h : Radius μ X m C)

include h

theorem Radius.inverse (hl : 0 ≤ l) (hl' : l < 2) :
    Integrable (fun x => X x ^ (-l)) μ ∧ (∫ x, X x ^ (-l) ∂μ) ≤ inverseFactor C l := by
  have he := dyadic_bound h.cont.measurable (fun x => (h.mem x).1) h.pos h.upper hl hl' two_pos
  have hu (x : Ω) : X x < 2 := (h.mem x).2.trans_lt one_lt_two
  simpa only [ite_eq_left (hu _), inverseFactor] using he

theorem Radius.inverse_low (hr : 0 < r) : Integrable (fun x => low r (X x)) μ ∧
    (∫ x, low r (X x) ∂μ) ≤ 4 * C * r := by
  have he := dyadic_bound h.cont.measurable (fun x => (h.mem x).1) h.pos h.upper
    zero_le_one one_lt_two hr
  simp only [Real.rpow_neg_one, show (2:ℝ)-1 = 1 by norm_num, Real.rpow_one] at he
  exact ⟨he.1, he.2.trans_eq (by ring)⟩

variable [CompactSpace Ω]

theorem Radius.low_mul (hr : 0 < r) {g : ℝ → ℝ} (hc : Continuous g)
    (hg : MonotoneOn g (Icc 0 1)) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ g t) :
    Integrable (fun x => low r (X x) * g (X x)) μ ∧
      (∫ x, low r (X x) * g (X x) ∂μ) ≤ 4 * C * r * ∫ x, g (X x) ∂μ := by
  obtain ⟨hi, hl⟩ := h.inverse_low hr
  have hc' : Continuous (fun x => g (X x)) := hc.comp h.cont
  have hj := hc'.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc'.continuousOn
  have hk := hi.mul_bdd hc'.aestronglyMeasurable (.of_forall (fun x => hB x (mem_univ _)))
  refine ⟨hk, (opposed hi hj hk ?_).trans
    (mul_le_mul_of_nonneg_right hl (integral_nonneg fun x => hn _ (h.mem x)))⟩
  filter_upwards [h.pos] with x hx
  filter_upwards [h.pos] with y hy
  rcases le_total (X x) (X y) with hxy | hyx
  · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (low_anti _ hx hxy))
      (sub_nonpos.mpr (hg (h.mem x) (h.mem y) hxy))
  · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (low_anti _ hy hyx))
      (sub_nonneg.mpr (hg (h.mem y) (h.mem x) hyx))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
