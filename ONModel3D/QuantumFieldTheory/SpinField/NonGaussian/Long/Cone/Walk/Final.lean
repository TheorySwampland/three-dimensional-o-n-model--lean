module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk.Test
import Mathlib.Tactic.FieldSimp

/-! The potential estimate in the form used after the arrival. A path from the origin with first mark at `y` is read by a bounded function `H`. If `H` has a linear modulus at the origin, the reading differs from `H 0` by the square root of the scale ratio and an arbitrarily small power of the initial radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk

open MeasureTheory Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

variable {U : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞}
  {v : Space → ℝ≥0} {e : Space} {t r B ξ C K : ℝ} {H : Space → ℝ}

/-- Split the reading into the missing mass and the displacement of the first mark. -/
theorem Field.read (h : Field U W) (hv : Admissible v) (hK : 0 ≤ K) (hH : Measurable H)
    (hb : ∀ y, |H y| ≤ K) (hd : ∀ y, |H y - H 0| ≤ K * ‖y‖) {a b : ℝ} (ha : 0 ≤ a) (hb' : 0 ≤ b)
    (hm : avoid W v 1 0 ≤ ENNReal.ofReal a)
    (hr : (∫⁻ y, ENNReal.ofReal (min ‖y‖ 1) ∂first W v) ≤ ENNReal.ofReal b) :
    |H 0 - ∫ y, (W v 0 y * v y).toReal * H y| ≤ K * (a + 2*b) := by
  have := (⟨(h.first_le hv).trans_lt ENNReal.one_lt_top⟩ : IsFiniteMeasure (first W v))
  have hq := h.density hv
  have hfin : ∀ᵐ y, W v 0 y * (v y : ℝ≥0∞) < ∞ :=
    ae_lt_top hq (ne_top_of_le_ne_top ENNReal.one_ne_top (h.total v hv 0))
  have he (f : Space → ℝ) : (∫ y, f y ∂first W v) = ∫ y, (W v 0 y * v y).toReal * f y :=
    integral_withDensity_eq_integral_toReal_smul hq hfin f
  rw [← he]
  have hi : Integrable H (first W v) :=
    Integrable.of_bound hH.aestronglyMeasurable K (ae_of_all _ fun y => hb y)
  have hc : Integrable (fun _ : Space => H 0) (first W v) := integrable_const _
  have hmin : Measurable fun y : Space => min ‖y‖ 1 := measurable_norm.min measurable_const
  have hn (y : Space) : 0 ≤ min ‖y‖ 1 := le_min (norm_nonneg y) zero_le_one
  have hw : Integrable (fun y : Space => 2*K*min ‖y‖ 1) (first W v) :=
    (Integrable.of_bound hmin.aestronglyMeasurable 1 (ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (hn y)]
      exact min_le_right _ _)).const_mul _
  have hsplit : H 0 - ∫ y, H y ∂first W v =
      (1 - (first W v).real univ) * H 0 - ∫ y, (H y - H 0) ∂first W v := by
    rw [integral_sub hi hc,integral_const,smul_eq_mul]
    ring
  have hu : (first W v).real univ ≤ 1 := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top (h.first_le hv)
  have h₁ : 1 - (first W v).real univ ≤ a := by
    have hh := h.avoid_add hv 1 0
    have hle : (∫⁻ y in ball 0 1, W v 0 y * v y) ≤ first W v univ := by
      rw [first,withDensity_apply _ .univ,Measure.restrict_univ]
      exact setLIntegral_le_lintegral _ _
    have ht := hh.symm.le.trans (add_le_add hm hle)
    rw [← ofReal_measureReal,← ENNReal.ofReal_add ha measureReal_nonneg,← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (add_nonneg ha measureReal_nonneg)] at ht
    linarith only [ht]
  have h₂ : |∫ y, (H y - H 0) ∂first W v| ≤ 2*K*b := by
    refine (abs_integral_le_integral_abs).trans ((integral_mono (hi.sub hc).abs hw fun y => ?_).trans ?_)
    · change |H y - H 0| ≤ 2*K*min ‖y‖ 1
      rcases le_total ‖y‖ 1 with h1 | h1
      · rw [min_eq_left h1]
        exact (hd y).trans (by nlinarith only [mul_nonneg hK (norm_nonneg y)])
      · rw [min_eq_right h1,mul_one]
        exact (abs_sub _ _).trans (by linarith only [hb y,hb 0])
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hmin.aestronglyMeasurable]
      exact ENNReal.toReal_le_of_le_ofReal hb' hr
  rw [hsplit]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hu)]
  have h₃ := mul_le_mul h₁ (hb 0) (abs_nonneg _) ha
  linarith only [h₂,h₃]

theorem Field.test (hξ : 0 < ξ) : ∃ B C : ℝ, 8 ≤ B ∧ 0 < C ∧
    ∀ {U : Space → ℝ≥0∞} {W : (Space → ℝ≥0) → Space → Space → ℝ≥0∞} {v : Space → ℝ≥0}
      {e : Space} {r K : ℝ} {H : Space → ℝ}, Field U W → 0 < r → r ≤ 1 → Shell U B r e v →
        0 ≤ K → Measurable H → (∀ y, |H y| ≤ K) → (∀ y, |H y - H 0| ≤ K * ‖y‖) →
        |H 0 - ∫ y, (W v 0 y * v y).toReal * H y| ≤
          K * (C * r^(-ξ) * √(size U r / size U 1)) := by
  obtain ⟨B,C,hB,hC,h⟩ := Field.tail hξ
  refine ⟨B,C+2+2*C/ξ,hB,by positivity,?_⟩
  intro U W v e r K H hF hr hr1 hv hK hH hb hd
  have ht (t : ℝ) (h₁ : r ≤ t) (h₂ : t ≤ 1) := h hF hr h₁ h₂ hv
  let ρ := √(size U r / size U 1)
  let L := r^(-ξ) * ρ
  have hL : 0 ≤ L := by positivity
  have hm := ht 1 hr1 le_rfl
  rw [div_one] at hm
  have hρ : r ≤ L := by
    have hp : 0 < size U 1 := hF.base.scale.pos one_pos
    have h₁ : r ≤ ρ := by
      refine (le_abs_self r).trans (Real.abs_le_sqrt ?_)
      have := (hF.base.scale.ratio hr hr1).1
      rwa [div_one] at this
    refine h₁.trans (le_mul_of_one_le_left (Real.sqrt_nonneg _) ?_)
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (neg_nonpos.mpr hξ.le)
  refine (hF.read hv.admissible hK hH hb hd (a := C*L) (b := r + C*L/ξ) (by positivity)
    (by positivity) (hm.trans_eq (by rw [mul_assoc])) ((hF.radius hv.admissible hξ hC.le hr ht).trans_eq
      (by rw [mul_assoc]))).trans (mul_le_mul_of_nonneg_left ?_ hK)
  rw [mul_assoc]
  change C*L + 2*(r+C*L/ξ) ≤ (C+2+2*C/ξ)*L
  have he : (C+2+2*C/ξ)*L = C*L+2*(L+C*L/ξ) := by ring
  rw [he]
  linarith only [hρ]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Walk
end
