module

public import Mathlib.Order.Filter.Cofinite
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Tactic.Linarith

/-! Selecting the two ends of a padded interval and combining their
errors, ising-ii/lateral.md, lines 75–79. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter
open scoped Topology

theorem exists_offsets {X : Type*} [TopologicalSpace X] {u : ℤ → X} {ν : X}
    (h : Tendsto u cofinite (𝓝 ν)) (r : ℕ) {F : X → ℝ} (hc : Continuous F)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (s : ℤ) (m : ℕ), s ≤ 0 ∧ 0 < s + m ∧
      |F (u (s - r - 1)) - F ν| ≤ δ ∧ |F (u (s + m + r + 1)) - F ν| ≤ δ := by
  have he : ∀ᶠ i in cofinite, |F (u i) - F ν| < δ := by
    simpa only [Function.comp_apply, Real.dist_eq] using
      Metric.tendsto_nhds.mp ((hc.tendsto ν).comp h) δ hd
  obtain ⟨l, hl, hl'⟩ :=
    ((he.filter_mono atBot_le_cofinite).and (eventually_le_atBot (-(r : ℤ) - 1))).exists
  obtain ⟨v, hv, hv'⟩ :=
    ((he.filter_mono atTop_le_cofinite).and (eventually_gt_atTop ((r : ℤ) + 1))).exists
  let s := l + r + 1
  let m := (v - r - 1 - s).toNat
  refine ⟨s, m, by omega, by omega, ?_, ?_⟩
  · rw [show s - r - 1 = l by omega]
    exact hl.le
  · rw [show s + m + r + 1 = v by omega]
    exact hv.le

theorem endpoints_le {x y z t T A B ε : ℝ}
    (hA : 0 < A) (hB : 0 < B) (_he : 0 ≤ ε)
    (ht : |t| ≤ ε * B) (hT : |T| ≤ ε * B)
    (hx : |x - A / B * t| ≤ ε * A) (hy : |y - A / B * T| ≤ ε * A)
    (_hz : 0 ≤ z) (h : 2 * z ≤ ε * A) :
    (x + z) + (y + z) ≤ 5 * ε * A := by
  have bound {u : ℝ} (hu : |u| ≤ ε * B) : A / B * u ≤ ε * A := by
    refine (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hu)
      (div_pos hA hB).le).trans_eq ?_
    rw [mul_left_comm, div_mul_cancel₀ _ hB.ne']
  linarith only [bound ht, bound hT, (abs_le.mp hx).2, (abs_le.mp hy).2, h]

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
end
