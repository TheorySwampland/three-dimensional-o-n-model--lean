module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Radius

/-! One normalised shell at a good radius. Its potential equals one at the centre and is bounded by a universal constant everywhere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State
open Height.Wave (Space)
open scoped Topology
variable {U ξ : Space → ℝ} {s t ε C : ℝ} {y : Space}

/-- A window away from its centre whose potential is one at the centre and at most C. -/
structure Ring (U : Space → ℝ) (C ε : ℝ) (ξ : Space → ℝ) : Prop where
  window : Window ξ ε
  hollow : ∃ ρ : ℝ, 0 < ρ ∧ ∀ x, ‖x‖ ≤ ρ → ξ x = 0
  one : pot U ξ 0 = 1
  cap : ∀ y, pot U ξ y ≤ C

theorem Core.shell_near (h : Core U) (ht : 0 < t) (hg : ball U t ≤ 432 * solid * (t^3 * U (mark (3*t))))
    (hy : ‖y‖ ≤ 6*t) : pot U (shell t) y ≤ 43200 * solid * (t^4 * U (mark (3*t))) := by
  have hs := h.scale 10 t (by norm_num)
  have hi : IntegrableOn (fun w => U w * t) (Metric.ball 0 (10*t)) := (h.integrable _).mul_const t
  have hb : pot U (shell t) y ≤ t * ball U (10*t) := by
    rw [ball,← integral_const_mul,← integral_indicator measurableSet_ball,pot_center]
    simp only [mul_comm t]
    have hm : Integrable fun w => U w * shell t (y-w) := by
      have := (h.integrand (shell_window t) y).comp_sub_left y
      simpa only [sub_sub_cancel] using this
    refine integral_mono hm (hi.integrable_indicator measurableSet_ball) fun w => ?_
    change U w * shell t (y-w) ≤ (Metric.ball (0:Space) (10*t)).indicator (fun w => U w * t) w
    by_cases hw : w ∈ Metric.ball (0:Space) (10*t)
    · rw [Set.indicator_of_mem hw]
      exact mul_le_mul_of_nonneg_left (shell_le ht.le _) (h.nonneg _)
    · rw [Set.indicator_of_notMem hw]
      rw [mem_ball_zero_iff,not_lt] at hw
      have := norm_sub_norm_le w y
      rw [norm_sub_rev] at this
      rw [(shell_window t).outside _ (by linarith),mul_zero]
  nlinarith only [hb,mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_left hg (by norm_num))) ht.le]

theorem shell_integral (ht : 0 < t) : ∫ x, shell t x ≤ 64 * solid * t^4 := by
  have hi : IntegrableOn (fun _ : Space => t) (Metric.ball 0 (4*t)) := integrableOn_const measure_ball_lt_top.ne
  refine (integral_mono (shell_window t).integrable (hi.integrable_indicator measurableSet_ball)
    fun w => ?_).trans_eq ?_
  · by_cases hw : w ∈ Metric.ball (0:Space) (4*t)
    · rw [Set.indicator_of_mem hw]
      exact shell_le ht.le _
    · rw [Set.indicator_of_notMem hw]
      rw [mem_ball_zero_iff,not_lt] at hw
      exact ((shell_window t).outside _ (by linarith)).le
  · rw [integral_indicator measurableSet_ball,setIntegral_const,solid_ball (by positivity),smul_eq_mul]
    ring

/-- A window seen from a point at distance t. -/
theorem Core.pot_far (h : Core U) (hf : Window ξ s) (ht : 0 < t) (hy : s+t ≤ ‖y‖) :
    pot U ξ y ≤ U (mark t) * ∫ x, ξ x := by
  rw [← integral_const_mul]
  refine integral_mono (h.integrand hf y) (hf.integrable.const_mul _) fun w => ?_
  change U (y-w) * ξ w ≤ U (mark t) * ξ w
  by_cases hw : s < ‖w‖
  · rw [hf.outside w hw,mul_zero,mul_zero]
  have := norm_sub_norm_le y w
  exact mul_le_mul_of_nonneg_right (h.anti _ _ (mark_ne ht) (by rw [mark_norm ht.le]; linarith)) (hf.nonneg w)

theorem Core.rings (h : Core U) : ∃ C : ℝ, 1 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ∃ ξ, Ring U C ε ξ := by
  refine ⟨691200,by norm_num,fun ε hε => ?_⟩
  obtain ⟨t,ht,hte,hg⟩ := h.good (show 0 < ε/3 by positivity)
  have hu := h.pos _ (mark_ne (show 0 < 3*t by positivity))
  have hs := solid_pos
  have hl := h.shell_lower ht
  have hp : 0 < pot U (shell t) 0 := lt_of_lt_of_le (by positivity) hl
  have hc (y : Space) : pot U (shell t) y ≤ 691200 * pot U (shell t) 0 := by
    have hl' : 43200 * solid * (t^4 * U (mark (3*t))) ≤ 691200 * pot U (shell t) 0 := by
      nlinarith only [hl]
    refine le_trans ?_ hl'
    rcases le_total ‖y‖ (6*t) with hy | hy
    · exact h.shell_near ht hg hy
    refine (h.pot_far (shell_window t) (show 0 < 3*t by positivity) (by linarith)).trans ?_
    refine (mul_le_mul_of_nonneg_left (shell_integral ht) hu.le).trans ?_
    have : 0 ≤ solid * (t^4 * U (mark (3*t))) := by positivity
    nlinarith only [this]
  refine ⟨fun x => (pot U (shell t) 0)⁻¹ * shell t x,((shell_window t).mul_const (inv_nonneg.mpr hp.le)).widen
    (by linarith),⟨t,ht,fun x hx => by rw [shell_inner hx,mul_zero]⟩,?_,fun y => ?_⟩
  · rw [pot_scale,inv_mul_cancel₀ hp.ne']
  · rw [pot_scale,inv_mul_le_iff₀ hp,mul_comm]
    exact hc y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
