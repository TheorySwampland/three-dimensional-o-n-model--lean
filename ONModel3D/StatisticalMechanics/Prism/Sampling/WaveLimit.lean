module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Wave
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Oscillation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Ring

/-! Passage to the sine transform after the limiting density has compact
support, prism/sampling.md, lines 72–82 and 95–99. To the left of a fixed
cut the small-argument estimate suffices for dominated convergence. The
remaining integral is uniformly small by integration by parts. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open MeasureTheory Real Filter Set
open scoped Topology

theorem tendsto_wave {w : ℕ → ℝ → ℂ} {v : ℝ → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hw : ∀ᶠ n in atTop, ContDiff ℝ 1 (w n) ∧ Integrable (w n) ∧
      (∀ t, ‖w n t‖ ≤ C) ∧ ∀ t, ‖deriv (w n) t‖ ≤ C)
    (_hv : Continuous v) (hs : HasCompactSupport v)
    (ht : ∀ t, Tendsto (fun n => w n t) atTop (𝓝 (v t))) (x : ℝ) :
    Tendsto (fun n => wave (w n) x) atTop (𝓝 (wave v x)) := by
  by_cases hx : x = 0
  · subst x
    simp [wave]
  have hx' := abs_pos.mpr hx
  let F (u : ℝ → ℂ) (t : ℝ) := (sin (x * exp (t/2)) : ℂ) * u t
  have hleft (a : ℝ) : Tendsto (fun n => ∫ t in Iic a, F (w n) t) atTop
      (𝓝 (∫ t in Iic a, F v t)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun t => |x| * C * exp ((1/2)*t)) ?_ ?_
      ((integrableOn_exp_mul_Iic (show (0:ℝ) < 1/2 by norm_num) a).const_mul _) ?_
    · filter_upwards [hw] with n hn
      exact (integrable_wave hn.1.continuous hn.2.1 x).integrableOn.aestronglyMeasurable
    · filter_upwards [hw] with n hn
      filter_upwards with t
      unfold F
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_mul_of_nonneg_left (hn.2.2.1 t) (abs_nonneg _)).trans ?_
      refine (mul_le_mul_of_nonneg_right abs_sin_le_abs hC).trans_eq ?_
      rw [abs_mul, abs_of_pos (exp_pos _), show t/2 = 1/2*t by ring]
      ring
    · exact ae_of_all _ fun t => (ht t).const_mul _
  have htail : Tendsto (fun a : ℝ => 8 * C * exp ((-1/2)*a)) atTop (𝓝 0) := by
    have he : Tendsto (fun a : ℝ => exp ((-1/2)*a)) atTop (𝓝 0) :=
      tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (by norm_num) tendsto_id)
    simpa only [mul_zero] using he.const_mul (8*C)
  obtain ⟨b, hb⟩ := hs.isCompact.bddAbove
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨a, ha, hb'⟩ := ((htail.eventually (gt_mem_nhds (mul_pos hx' (half_pos hε)))).and
    (eventually_ge_atTop b)).exists
  have he : (∫ t in Iic a, F v t) = wave v x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro t h
    have hn : t ∉ tsupport v := fun ht' => h ((hb ht').trans hb')
    simp only [F, image_eq_zero_of_notMem_tsupport hn, mul_zero]
  have hl := hleft a
  rw [he] at hl
  filter_upwards [hw, Metric.tendsto_nhds.mp hl (ε/2) (half_pos hε)] with n hn hL
  have hR : ‖∫ t in Ioi a, F (w n) t‖ < ε/2 := by
    apply lt_of_mul_lt_mul_left _ hx'.le
    exact (norm_integral_sin_exp_Ioi_le hn.1 hn.2.1 hn.2.2.1 hn.2.2.2 x a).trans_lt ha
  have hi : Integrable (F (w n)) := integrable_wave hn.1.continuous hn.2.1 x
  change dist (∫ t, F (w n) t) (wave v x) < ε
  rw [← integral_add_compl (s := Iic a) measurableSet_Iic hi, compl_Iic]
  refine lt_of_le_of_lt (dist_triangle _ (∫ t in Iic a, F (w n) t) _) ?_
  rw [dist_eq_norm, add_sub_cancel_left]
  exact (add_lt_add hR hL).trans_eq (add_halves ε)

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
