module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral.Jet
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform comparison of transferred squared norms at every scale -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral

open MeasureTheory Set

variable {q r : ℝ}

open Poisson
open scoped ContDiff Topology

variable {σ : Measure ℝ} {C ε : ℝ} {g : ℝ → ℝ}

@[expose] noncomputable def cost (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q)
    (g : ℝ → ℝ) (a s : ℝ) := ‖transfer q h (profile q (jet q g 0 0) a s)‖^2

private theorem square_le (q : ℝ) (h : σ ≤ ENNReal.ofReal C • weight q) (s : ℝ) (X Y : Lp ℂ 2 (weight q)) :
    |‖transfer q h (dilation q (Real.exp s) (Real.exp_pos s) X)‖^2 -
      ‖transfer q h (dilation q (Real.exp s) (Real.exp_pos s) Y)‖^2| ≤
      (‖transfer q h‖*‖X-Y‖) * (‖transfer q h‖*‖X‖ + ‖transfer q h‖*‖Y‖) := by
  let D := dilation q (Real.exp s) (Real.exp_pos s)
  let T := transfer q h
  rw [sq_sub_sq,mul_comm,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  refine mul_le_mul ((abs_norm_sub_norm_le ..).trans ?_) ?_
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
  · rw [← map_sub,← map_sub]
    exact (T.le_opNorm (D (X-Y))).trans_eq (by rw [LinearIsometry.norm_map])
  simpa only [LinearIsometry.norm_map] using add_le_add (T.le_opNorm (D X)) (T.le_opNorm (D Y))

theorem cost_close (hq : 0 < q) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g)
    (h : σ ≤ ENNReal.ofReal C • weight q) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ a, |a| < δ → ∀ s, |cost q h g a s-cost q h g 0 s| ≤ ε := by
  obtain ⟨k,hk⟩ := exists_nat_gt (q/2)
  have hk' : q < 2*(k:ℝ) := by linarith only [hk]
  obtain ⟨δ,hδ,B,hB,hj⟩ := jets q hg hc k
  have hz := hj 0 0 (by simp)
  have hu : |(0:ℝ)| < δ := by simpa using hδ
  let W (a : ℝ) := profile q (jet q g 0 0) a 0
  have ht : ContinuousAt W 0 :=
    (profile_continuous hq hk' _ hδ hB (fun a ha s =>
      ⟨(hz a ha s).1,(hz a ha s).2.1⟩) (s := 0) hu).comp (f := fun y => (y,(0:ℝ)))
      (show ContinuousAt (fun y => (y,(0:ℝ))) (0:ℝ) by fun_prop)
  let V (a : ℝ) := (‖transfer q h‖*‖W a-W 0‖) *
    (‖transfer q h‖*‖W a‖ + ‖transfer q h‖*‖W 0‖)
  have hv : ContinuousAt V 0 := by unfold V; fun_prop
  have he : V 0 < ε := by simpa [V] using hε
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp (hv.eventually (gt_mem_nhds he))
  have hd (a s : ℝ) (hh : |a| < δ) :
      profile q (jet q g 0 0) a s = dilation q (Real.exp s) (Real.exp_pos s) (W a) := by
    have ht : Continuous (jet q g 0 0 a) :=
      continuous_iff_continuousAt.mpr fun t => (hz a hh t).1.comp
        (show ContinuousAt (fun y => (a,y)) t by fun_prop)
    simpa only [W,profile,mul_zero,zero_div,Real.exp_zero,one_smul] using
      log_shift hq hk' _ ht (fun t => (hz a hh t).2.1) s
  refine ⟨min δ r,lt_min hδ hr,fun a hh s => ?_⟩
  rw [cost,cost,hd a s (lt_min_iff.mp hh).1,hd 0 s hu]
  exact (square_le q h s (W a) (W 0)).trans (ha
    (show dist a 0 < r by rw [Real.dist_eq,sub_zero]; exact (lt_min_iff.mp hh).2)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Spectral
