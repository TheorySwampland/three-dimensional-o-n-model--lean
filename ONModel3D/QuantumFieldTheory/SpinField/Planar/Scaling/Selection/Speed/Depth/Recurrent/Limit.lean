module

public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Tactic.Linarith

/-! A real reading and its restarted approximations have the same
limit when the error tends to zero with the restart depth. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth

open Filter
open scoped Topology

theorem restart_limit {l : Filter ℕ} [l.NeBot] {x δ u : ℕ → ℝ} {Y : ℕ → ℕ → ℝ}
    (hd : Tendsto δ atTop (𝓝 0)) (hy : ∀ k, Tendsto (fun n => Y n k) l (𝓝 (u k)))
    (hx : ∀ k, ∀ᶠ n in l, |x n - Y n k| ≤ δ k) :
    ∃ p : ℝ, Tendsto x l (𝓝 p) ∧ Tendsto u atTop (𝓝 p) := by
  have hdist (i j : ℕ) : |u i - u j| ≤ δ i + δ j := by
    apply le_of_tendsto (((hy i).sub (hy j)).abs)
    filter_upwards [hx i, hx j] with n hi hj
    exact (abs_sub_le (Y n i) (x n) (Y n j)).trans (add_le_add (by rwa [abs_sub_comm]) hj)
  have hc : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hd.eventually_lt_const (half_pos hε))
    refine ⟨N, fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    exact (hdist i j).trans_lt (by linarith only [hN i hi, hN j hj])
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨p, Metric.tendsto_nhds.mpr ?_, hp⟩
  intro ε hε
  have hε' : 0 < ε / 3 := by linarith only [hε]
  obtain ⟨k, hkδ, hkp⟩ := ((hd.eventually_lt_const hε').and
    (Metric.tendsto_nhds.mp hp (ε / 3) hε')).exists
  filter_upwards [hx k, Metric.tendsto_nhds.mp (hy k) (ε / 3) hε'] with n hn hY
  rw [← Real.dist_eq] at hn
  linarith only [dist_triangle (x n) (Y n k) p, dist_triangle (Y n k) (u k) p,
    hn, hkδ, hkp, hY]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth
end
