module

public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Tactic.Linarith

/-! Near a positive reference reading, a single tolerance controls the
two relative errors and the change of the quadratic target. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap

open Filter
open scoped Topology

theorem return_error {b g ε : ℝ} (hg : 0 < g) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {u v : ℝ}, |u-g| < δ → |v-g| < δ →
      δ + |b*g^2 - b*u^2| ≤ ε*u^2 ∧ |v-u| ≤ ε*u ∧ v ≤ 16*u := by
  have hp := mul_pos hε (sq_pos_of_pos hg)
  have ha : ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g),
      ε*g^2/2 + |b*g^2 - b*p.1^2| < ε*p.1^2 := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa only [sub_self, abs_zero, add_zero] using half_lt_self hp
  have hb : ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g), |p.2-p.1| < ε*p.1 := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    simpa only [sub_self, abs_zero] using mul_pos hε hg
  have hc : ∀ᶠ p : ℝ × ℝ in 𝓝 (g,g), p.2 < 16*p.1 := by
    refine ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) ?_
    linarith only [hg]
  obtain ⟨d,hd,ht⟩ := Metric.eventually_nhds_iff.mp (ha.and (hb.and hc))
  refine ⟨min d (ε*g^2/2), lt_min hd (half_pos hp), fun {u v} hu hv => ?_⟩
  have hdist : dist (u,v) (g,g) < d := by
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨hu.trans_le (min_le_left _ _), hv.trans_le (min_le_left _ _)⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht hdist
  exact ⟨le_trans (add_le_add (min_le_right _ _) le_rfl) h₁.le, h₂.le, h₃.le⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Orbit.Gap
