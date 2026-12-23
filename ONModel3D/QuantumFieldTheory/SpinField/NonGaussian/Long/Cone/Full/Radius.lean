module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full.Profile

/-! Good radii occur at arbitrarily small scales. At such a radius the ball mass is comparable with the mass in one shell. Otherwise the ball mass would lose less than a factor two at every scale, against its linear bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full

open MeasureTheory Filter
open State
open Height.Wave (Space)
open scoped Topology
variable {U : Space → ℝ} {s t : ℝ}

theorem Core.shell_mass (h : Core U) (ht : 0 < t) :
    ball U (6*t) ≤ ball U (3*t) + (6*t)^3 * solid * U (mark (3*t)) := by
  have h₀ := h.nonneg (mark (3*t))
  have hc : Integrable (fun _ : Space => U (mark (3*t))) (volume.restrict (Metric.ball 0 (6*t))) :=
    integrableOn_const (s := Metric.ball (0:Space) (6*t)) measure_ball_lt_top.ne
  have hi : IntegrableOn ((Metric.ball (0:Space) (3*t)).indicator U) (Metric.ball 0 (6*t)) :=
    ((h.integrable (3*t)).integrable_indicator measurableSet_ball).integrableOn
  calc
    ball U (6*t) ≤ ∫ x in Metric.ball (0:Space) (6*t),
        ((Metric.ball (0:Space) (3*t)).indicator U x + U (mark (3*t))) := by
      refine integral_mono_ae (h.integrable _) (hi.add hc) (ae_restrict_of_ae (off_zero.mono fun x hx => ?_))
      change U x ≤ (Metric.ball (0:Space) (3*t)).indicator U x + U (mark (3*t))
      by_cases hm : x ∈ Metric.ball (0:Space) (3*t)
      · rw [Set.indicator_of_mem hm]
        exact le_add_of_nonneg_right h₀
      · rw [Set.indicator_of_notMem hm,zero_add]
        rw [mem_ball_zero_iff,not_lt] at hm
        exact h.anti _ _ (mark_ne (by positivity)) ((mark_norm (by positivity)).trans_le hm)
    _ = _ := by
      rw [integral_add hi hc,setIntegral_indicator measurableSet_ball,setIntegral_const,
        solid_ball (by positivity),smul_eq_mul,Set.inter_eq_right.mpr (Metric.ball_subset_ball (by linarith))]
      rfl

theorem Core.good (h : Core U) (hs : 0 < s) :
    ∃ t, 0 < t ∧ t ≤ s ∧ ball U t ≤ 432 * solid * (t^3 * U (mark (3*t))) := by
  by_contra! hn
  obtain ⟨C,hC⟩ := h.linear
  let l := min s (1/3)
  have hl : 0 < l := lt_min hs (by norm_num)
  have hstep (n : ℕ) : ball U (6*(l/2^(n+1))) ≤ 3/2 * ball U (3*(l/2^(n+1))) := by
    have ht : 0 < l/2^(n+1) := by positivity
    have hle : l/2^(n+1) ≤ s := (div_le_self hl.le (one_le_pow₀ one_le_two)).trans (min_le_left ..)
    have h₁ := hn _ ht hle
    have h₂ := h.shell_mass ht
    have h₃ : ball U (l/2^(n+1)) ≤ ball U (3*(l/2^(n+1))) :=
      setIntegral_mono_set (h.integrable _) (.of_forall h.nonneg)
        (.of_forall (Metric.ball_subset_ball (by linarith)))
    linarith only [h₁,h₂,h₃]
  have hit (n : ℕ) : ball U (3*l) ≤ (3/2)^n * ball U (3*(l/2^n)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      refine ih.trans ?_
      have he : 3*(l/2^n) = 6*(l/2^(n+1)) := by rw [pow_succ]; ring
      rw [he,pow_succ (3/2:ℝ),mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep n) (by positivity)
  have hb (n : ℕ) : ball U (3*l) ≤ C*(3*l) * (3/4)^n := by
    refine (hit n).trans ((mul_le_mul_of_nonneg_left (hC _ (by positivity) ?_) (by positivity)).trans_eq ?_)
    · have : l/2^n ≤ l := div_le_self hl.le (one_le_pow₀ one_le_two)
      have h3 : l ≤ 1/3 := min_le_right ..
      linarith
    · rw [show (3/4:ℝ) = 3/2*(1/2) by norm_num,mul_pow,one_div_pow]
      ring
  have ht : Tendsto (fun n : ℕ => C*(3*l) * (3/4:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num : (3/4:ℝ) < 1)).const_mul (C*(3*l))
  exact (h.ball_pos (show 0 < 3*l by positivity)).not_ge (ge_of_tendsto' ht hb)

/-- The profile of one shell. -/
def shell (t : ℝ) (x : Space) : ℝ := max 0 (t-|‖x‖-2*t|)

theorem shell_window (t : ℝ) : Window (shell t) (3*t) :=
  ⟨by unfold shell; fun_prop,fun _ => le_max_left ..,fun x hx =>
    max_eq_left (by have := le_abs_self (‖x‖-2*t); linarith)⟩

theorem shell_inner {x : Space} (h : ‖x‖ ≤ t) : shell t x = 0 :=
  max_eq_left (by have := neg_le_abs (‖x‖-2*t); linarith)

theorem shell_le (ht : 0 ≤ t) (x : Space) : shell t x ≤ t :=
  max_le ht (sub_le_self _ (abs_nonneg _))

theorem Core.shell_lower (h : Core U) (ht : 0 < t) :
    t/2 * ((t/2)^3 * solid * U (mark (3*t))) ≤ pot U (shell t) 0 := by
  have hm : Integrable fun y => U (0-y) * shell t y := h.integrand (shell_window t) 0
  have hc : IntegrableOn (fun _ : Space => t/2 * U (mark (3*t))) (Metric.ball (mark (2*t)) (t/2)) :=
    integrableOn_const measure_ball_lt_top.ne
  have he : t/2 * ((t/2)^3 * solid * U (mark (3*t))) =
      ∫ _ in Metric.ball (mark (2*t)) (t/2), t/2 * U (mark (3*t)) := by
    rw [setIntegral_const,solid_ball (half_pos ht).le,smul_eq_mul]
    ring
  rw [he]
  refine (setIntegral_mono_on hc hm.integrableOn measurableSet_ball fun x hx => ?_).trans
      (setIntegral_le_integral hm (.of_forall fun y => mul_nonneg (h.nonneg _) ((shell_window t).nonneg _)))
  rw [Metric.mem_ball,dist_eq_norm] at hx
  have hn := mark_norm (show 0 ≤ 2*t by positivity)
  have h₁ := norm_sub_norm_le x (mark (2*t))
  have h₂ := norm_sub_norm_le (mark (2*t)) x
  rw [norm_sub_rev] at h₂
  have hx₀ : x ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [zero_sub,h.even,mul_comm]
  refine mul_le_mul (h.anti x _ hx₀ (by rw [mark_norm (by positivity)]; linarith)) ?_ (half_pos ht).le (h.nonneg _)
  refine le_max_of_le_right ?_
  have : |‖x‖-2*t| ≤ t/2 := abs_le.mpr ⟨by linarith,by linarith⟩
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Full
end
