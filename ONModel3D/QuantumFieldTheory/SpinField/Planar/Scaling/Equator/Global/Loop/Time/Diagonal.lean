module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Partition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On the diagonal we move both radii together. The discrepancy between
the two staggered readings is paid by translating the same decreasing
force. Its integral tends to zero, without taking a trace of an almost
everywhere identity on a line. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open MeasureTheory Filter Real Set
open scoped Topology

variable {V W : ℝ → ℝ → ℝ} {G p : ℝ → ℝ} {a b C : ℝ}

private theorem shifts (hp : Antitone p) (a b : ℝ) :
    Continuous (fun d => ∫ v in a..b, p (v+d)) := by
  have hi : ∀ u v, IntervalIntegrable p volume u v := fun _ _ => hp.intervalIntegrable
  have h := intervalIntegral.continuous_primitive hi 0
  have he : (fun d => ∫ v in a..b, p (v+d)) =
      fun d => (∫ v in (0 : ℝ)..(b+d), p v) - ∫ v in (0 : ℝ)..(a+d), p v := by
    funext d
    rw [intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)]
  rw [he]
  exact (h.comp (continuous_const.add continuous_id')).sub
    (h.comp (continuous_const.add continuous_id'))

private theorem spread (hp : Antitone p) (hab : a ≤ b)
    (hi : ∀ d, IntervalIntegrable (fun v => W v (v+d)) volume a b)
    (hd : ∀ v ∈ Icc a b, ∀ d : ℝ, 0 < d →
      W v (v-d) - W v (v+d) ≤ C * (p (v-d) - p (v+d))) {d : ℝ} (hdp : 0 < d) :
    (∫ v in a..b, W v (v-d)) - (∫ v in a..b, W v (v+d)) ≤
      C * ((∫ v in a..b, p (v+ -d)) - (∫ v in a..b, p (v+d))) := by
  have ip (x : ℝ) : IntervalIntegrable (fun v => p (v+x)) volume a b :=
    Antitone.intervalIntegrable (fun _ _ h => hp (add_le_add h le_rfl))
  have hw : IntervalIntegrable (fun v => W v (v-d)) volume a b := by
    simpa only [sub_eq_add_neg] using hi (-d)
  rw [← intervalIntegral.integral_sub hw (hi d),
    ← intervalIntegral.integral_sub (ip _) (ip _), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hab (hw.sub (hi d))
    (((ip (-d)).sub (ip d)).const_mul C) ?_
  intro v hv
  simpa only [sub_eq_add_neg] using hd v hv d hdp

/-- Only the force on the diagonal needs to be monotone in the common radius. -/
theorem diagonal
    (hs : ∀ x y, V x y = V y x)
    (hv : ∀ a b y, V b y - V a y =
      π/2 * (∫ v in a..b, G v) + π * (∫ v in a..b, W v y))
    (hg : ∀ a b, IntervalIntegrable G volume a b)
    (hw : ∀ a b y, IntervalIntegrable (fun v => W v y) volume a b)
    (hm : ∀ v, Antitone (W v)) (hp : Antitone p) (hab : a ≤ b)
    (hi : ∀ d, IntervalIntegrable (fun v => W v (v+d)) volume a b)
    (hd : ∀ v ∈ Icc a b, ∀ d : ℝ, 0 < d →
      W v (v-d) - W v (v+d) ≤ C * (p (v-d) - p (v+d))) :
    V b b - V a a =
      π * (∫ v in a..b, G v) + 2*π * (∫ v in a..b, W v v) := by
  let J (d : ℝ) := ∫ v in a..b, p (v+d)
  let R (d : ℝ) := 2*π * (C * (J (-d) - J d))
  have hJ : Continuous J := shifts hp a b
  have hR : Continuous R := by unfold R; fun_prop
  have ht : Tendsto R (𝓝[>] 0) (𝓝 0) := by
    simpa only [show R 0 = 0 by simp [R]] using (hR.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have h0 : IntervalIntegrable (fun v => W v v) volume a b := by simpa using hi 0
  apply sub_eq_zero.mp
  refine abs_eq_zero.mp (le_antisymm ?_ (abs_nonneg _))
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with d hdp
  have hpos : 0 < d := hdp
  have hi' : IntervalIntegrable (fun v => W v (v-d)) volume a b := by
    simpa only [sub_eq_add_neg] using hi (-d)
  have hu := partition_upper hs hv hg hw hm hab hpos hi'
  have hl := partition hs hv hg hw hm hab hpos (hi d)
  have hm' := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hab h0 hi'
      (fun v _ => hm v (sub_le_self v hpos.le))) (mul_pos two_pos pi_pos).le
  have hn := mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_on hab (hi d) h0
      (fun v _ => hm v (le_add_of_nonneg_right hpos.le))) (mul_pos two_pos pi_pos).le
  have hc := mul_le_mul_of_nonneg_left (spread hp hab hi hd hpos) (mul_pos two_pos pi_pos).le
  unfold R J
  rw [abs_le]
  constructor <;> linarith only [hc, hu, hl, hm', hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
