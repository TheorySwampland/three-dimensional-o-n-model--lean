module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Log
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two smooth cutoffs exclude the center and its antipode.
Their logarithmic scales vary together, leaving any fixed compact
annulus unchanged at sufficiently late stages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

open scoped ContDiff

def gate (n x : ℝ) := if 0 < x then smoothTransition (n + log x) else 0

def window (n : ℝ) (q : Point 2) := gate n (chord 0 q / 4) * gate n (1 - chord 0 q / 4)

theorem gate_range (n x : ℝ) : gate n x ∈ Icc (0 : ℝ) 1 := by
  unfold gate
  split
  · exact ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem window_range (n : ℝ) (q : Point 2) : window n q ∈ Icc (0 : ℝ) 1 := by
  have h := gate_range n (chord 0 q / 4)
  have h' := gate_range n (1 - chord 0 q / 4)
  exact ⟨mul_nonneg h.1 h'.1, (mul_le_of_le_one_right h.1 h'.2).trans h.2⟩

theorem gate_zero {n x : ℝ} (h : x ≤ exp (-n)) : gate n x = 0 := by
  unfold gate
  split
  · rename_i hx
    exact smoothTransition.zero_of_nonpos (by linarith only [(log_le_iff_le_exp hx).mpr h])
  · rfl

theorem gate_eventually {x : ℝ} (hx : 0 < x) : ∀ᶠ n in atTop, gate n x = 1 := by
  filter_upwards [eventually_ge_atTop (1 - log x)] with n hn
  rw [gate, ite_eq_left hx, smoothTransition.one_of_one_le (by linarith only [hn])]

theorem window_eventually {q : Point 2} (hq : q ≠ 0) :
    ∀ᶠ n in atTop, window n q = 1 := by
  have hp : 0 < chord 0 q / 4 := div_pos (chord_positive hq.symm) (by norm_num)
  have ha : 0 < 1 - chord 0 q / 4 := by linarith only [chord_lt q]
  filter_upwards [gate_eventually hp, gate_eventually ha] with n hn ha'
  rw [window, hn, ha', one_mul]

theorem gate_smooth (n : ℝ) : ContDiff ℝ ∞ (gate n) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : 0 < x
  · have h : ContDiffAt ℝ ∞ (fun t => smoothTransition (n + log t)) x :=
      smoothTransition.contDiffAt.comp x
        (contDiffAt_const.add (contDiffAt_log.mpr hx.ne'))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact ite_eq_left hy
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [ge_mem_nhds (lt_of_le_of_lt (le_of_not_gt hx) (exp_pos (-n)))] with y hy
    exact gate_zero hy

private theorem smooth_distance : ContDiff ℝ ∞ (chord 0) := by
  have he : chord 0 = fun q : Point 2 => radius q ^ 2 / (1 + radius q ^ 2 / 4) :=
    funext chord_origin
  rw [he]
  exact smooth_radius.div (contDiff_const.add (smooth_radius.div_const 4)) (fun _ => by positivity)

theorem window_smooth (n : ℝ) : ContDiff ℝ ∞ (window n) := by
  have hc := smooth_distance
  exact ((gate_smooth n).comp (hc.div_const 4)).mul
    ((gate_smooth n).comp (contDiff_const.sub (hc.div_const 4)))

theorem window_center (n : ℝ) : window n =ᶠ[𝓝 (0 : Point 2)] 0 := by
  have hc : Continuous (fun q : Point 2 => chord 0 q / 4) := smooth_distance.continuous.div_const _
  have he : chord 0 0 / 4 < exp (-n) := by rw [chord_self, zero_div]; exact exp_pos _
  filter_upwards [hc.continuousAt.eventually_le_const he] with q hq
  rw [window, gate_zero hq, zero_mul, Pi.zero_apply]

theorem window_compact (n : ℝ) : HasCompactSupport (window n) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point 2) (4 * exp n + 1)) fun q hq => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (Collision.norm_le_radius _).trans (le_of_not_gt fun h => hq ?_)
  rw [Stress.Geometry.interaction_radius] at h
  have hu : 1 - chord 0 q / 4 ≤ exp (-n) := by
    rw [opposite_origin, exp_neg]
    apply inv_anti₀ (exp_pos n)
    unfold quadratic
    linarith only [h, exp_pos n, sq_nonneg (radius q - 1)]
  rw [window, gate_zero hu, mul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Cap
end
