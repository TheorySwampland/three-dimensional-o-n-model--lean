module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Law.Trace.Energy

/-! Bounds for a single axis spectrum. The Laplace transform decreases
in the radius. Thus one bounded reading per interval bounds the whole
profile, and a sufficiently small reading controls a growing interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Filter MeasureTheory Law.Trace
open scoped Topology

variable {v : ℝ → ℝ} (h : AxisSpectrum v)

include h

private theorem positive_axis : ∀ᵐ x ∂energy h.d, 0 ≤ x := by
  unfold energy
  rw [ae_withDensity_iff (h.monotone.measurable.indicator measurableSet_Ioi).ennreal_ofReal]
  refine .of_forall fun x hx => le_of_not_gt fun hx' => hx ?_
  rw [Set.indicator_of_notMem (show x ∉ Set.Ioi 0 from not_lt_of_ge hx'.le),
    ENNReal.ofReal_zero]

theorem propagate {s t : ℝ} (hst : s ≤ t) :
    v t ≤ Real.exp (6 * (t - s)) * v s := by
  have hi := integral_mono_ae (h.integrable _ (Real.exp_pos t))
    (h.integrable _ (Real.exp_pos s)) (by
      filter_upwards [positive_axis h] with x hx
      exact Real.exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hst) hx)))
  rw [h.value _ (Real.exp_pos t), h.value _ (Real.exp_pos s), Real.log_exp, Real.log_exp,
    inv_mul_le_iff₀ (by positivity), ← mul_assoc, ← div_eq_mul_inv,
    ← Real.exp_mul_natCast, ← Real.exp_mul_natCast, ← Real.exp_sub] at hi
  norm_num at hi
  rwa [show 6 * (t - s) = t * 6 - s * 6 by ring]

theorem zero_of_windows
    (hw : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ r : ℝ, ∃ s, |s - r| ≤ B ∧ v s ≤ ε) :
    ∃ t, v t = 0 := by
  obtain ⟨B,hB⟩ := hw 1 one_pos
  have hb (t : ℝ) : v t ≤ Real.exp (12 * B) := by
    obtain ⟨s,hs,hv⟩ := hB (t - B)
    obtain ⟨hl,hr⟩ := abs_le.mp hs
    refine (propagate h (show s ≤ t by linarith)).trans ?_
    exact (mul_le_of_le_one_right (Real.exp_pos _).le hv).trans
      (Real.exp_le_exp.mpr (by linarith))
  have hn (t : ℝ) : 0 ≤ v t := by
    have ht := h.value _ (Real.exp_pos t)
    rw [Real.log_exp] at ht
    have hi : 0 ≤ (Real.exp t ^ 6)⁻¹ * v t := ht ▸
      integral_nonneg (fun _ => (Real.exp_pos _).le)
    exact nonneg_of_mul_nonneg_right hi (by positivity)
  have he (i : ℕ) : ∃ s, v s ≤ Real.exp (-13 * (i:ℝ)) := by
    obtain ⟨_,hi⟩ := hw _ (Real.exp_pos (-13 * (i:ℝ)))
    obtain ⟨s,_,hs⟩ := hi 0
    exact ⟨s,hs⟩
  choose s hs using he
  refine (h.profile hb).exists_zero (s := fun i => s i + (i:ℝ)) (fun u => ?_)
  refine squeeze_zero' (.of_forall fun i => hn _) ?_
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |u|)] with i hi
  obtain ⟨hl,hr⟩ := abs_le.mp hi
  refine (propagate h (show s i ≤ s i + i + u by linarith)).trans ?_
  refine (mul_le_mul_of_nonneg_left (hs i) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, Function.comp_apply, Real.exp_le_exp]
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
