module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Optimizer.Polish
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Remove the positive floor before optimizing the scalar weight.
Folding the diameter first allows domination by two fixed prices,
without comparing derivatives at the pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip

open MeasureTheory Filter Set Real
open scoped Topology

private theorem sandwich {f : ℝ → ℝ} {F : ℝ → ℝ → ℝ}
    (hi : IntegrableOn f (Ioo 0 1)) (ha : ∀ ε, 0 < ε → IntegrableOn (F ε) (Ioo 0 1))
    (ho : ∀ ε ∈ Ioc (0 : ℝ) 1, ∀ᵐ x ∂volume.restrict (Ioo 0 1), F ε x ∈ Icc (f x) (F 1 x))
    (ht : ∀ᵐ x ∂volume.restrict (Ioo 0 1), Tendsto (fun ε => F ε x) (𝓝[>] 0) (𝓝 (f x))) :
    Tendsto (fun ε => ∫ x in Ioo (0 : ℝ) 1, F ε x) (𝓝[>] 0) (𝓝 (∫ x in Ioo (0 : ℝ) 1, f x)) := by
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioc (0 : ℝ) 1 := Ioc_mem_nhdsGT one_pos
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |f x| + |F 1 x|)
    (hp.mono fun e he => (ha e he.1).aestronglyMeasurable) ?_
    (hi.abs.add (ha 1 one_pos).abs) ht
  filter_upwards [hp] with ε he
  filter_upwards [ho ε he] with x hx
  rw [Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith only [hx.1, neg_le_abs (f x), abs_nonneg (F 1 x)],
    by linarith only [hx.2, le_abs_self (F 1 x), abs_nonneg (f x)]⟩

private theorem log_sandwich {a b ε : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (he : ε ∈ Ioc (0 : ℝ) 1) :
    log (a + ε * b) ∈ Icc (log a) (log (a + 1 * b)) :=
  ⟨log_le_log ha (le_add_of_nonneg_right (mul_nonneg he.1.le hb)),
    log_le_log (add_pos_of_pos_of_nonneg ha (mul_nonneg he.1.le hb))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he.2 hb))⟩

private theorem log_limit {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun ε => log (a + ε * b)) (𝓝[>] 0) (𝓝 (log a)) := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun ε => a + ε * b) (𝓝[>] 0) (𝓝 a) := by
    simpa only [zero_mul, add_zero] using (tendsto_const_nhds (x := a)).add (ht.mul_const b)
  exact hl.log ha.ne'

variable {F : ℝ → ℝ} {c : ℝ}

theorem lowerLog_limit (h : Density F) (h₂ : ContDiff ℝ 2 F) (s : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => ∫ u in Ioo (0 : ℝ) 1, folded (lowerLog F s c ε) u)
      (𝓝[>] 0) (𝓝 (∫ u in Ioo (0 : ℝ) 1, folded (log ∘ diameterNorm F s c) u)) := by
  refine sandwich (diameter_price h s hc).1 (fun _ => lowerLog_integrable h h₂ s hc) ?_ ?_
  · intro ε he
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    have hp : u ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num) hu
    have hn : -u ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg hu.2, (neg_neg_of_pos hu.1).trans zero_lt_one⟩
    have hb : 0 ≤ baseWeight u / u^2 :=
      div_nonneg (div_nonneg (diameter_pos hp).le (by norm_num)) (sq_nonneg _)
    have hl := log_sandwich (diameter_norm_pos F s c hp) (sq_nonneg u) he
    have hr := log_sandwich (diameter_norm_pos F s c hn) (sq_nonneg (-u)) he
    exact ⟨mul_le_mul_of_nonneg_left (add_le_add hl.1 hr.1) hb,
      mul_le_mul_of_nonneg_left (add_le_add hl.2 hr.2) hb⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hp : u ∈ Ioo (-1 : ℝ) 1 := Ioo_subset_Ioo_left (by norm_num) hu
  have hn : -u ∈ Ioo (-1 : ℝ) 1 := ⟨neg_lt_neg hu.2, (neg_neg_of_pos hu.1).trans zero_lt_one⟩
  exact ((log_limit (diameter_norm_pos F s c hp) (u^2)).add
    (log_limit (diameter_norm_pos F s c hn) ((-u)^2))).const_mul (baseWeight u / u^2)

theorem upperLog_limit (h : Density F) (s c : ℝ) :
    Tendsto (fun ε => ∫ r in Ioo (0 : ℝ) 1, upperLog F s c ε r)
      (𝓝[>] 0) (𝓝 (∫ r in Ioo (0 : ℝ) 1, log (arcNorm F s c r))) := by
  refine sandwich (arc_price h s c).1 (fun _ => upperLog_integrable h s c) ?_ ?_
  · intro ε he
    filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume c)]
      with r hr hn
    simpa only [Function.comp_apply, upperLog, mul_one] using
      log_sandwich (arc_norm_pos F s hr hn) zero_le_one he
  filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae (Measure.ae_ne volume c)]
    with r hr hn
  simpa only [Function.comp_apply, upperLog, mul_one] using log_limit (arc_norm_pos F s hr hn) 1

theorem totalCost_limit (h : Density F) (h₂ : ContDiff ℝ 2 F) (s : ℝ)
    (hc : c ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun ε => totalCost (lowerLog F s c ε) (upperLog F s c ε)) (𝓝[>] 0)
      (𝓝 (bias F s c)) := by
  rw [← logarithmic_price h s hc]
  exact (lowerLog_limit h h₂ s hc).add (upperLog_limit h s c)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Strip
