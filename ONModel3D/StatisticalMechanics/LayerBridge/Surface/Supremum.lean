module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Buffered
public import ONModel3D.StatisticalMechanics.Lateral.Entropy
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Positivity

/-! Supremum of the relative entropy over two laws with the original
kernels throughout an enlarged cube, os/vector/surface.md, lines 3–10. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter MeasureTheory
open scoped Topology

def worst (N : ℕ+) (β : ℝ) (L w : ℕ) : ℝ :=
  sSup {z | ∃ μ ν : ProbabilityMeasure (SpinConfiguration N),
    InRegion β (box (L+w)) μ ∧ InRegion β (box (L+w)) ν ∧
      Lateral.entropy β (box L) μ ν = z}

theorem worst_nonneg (N : ℕ+) (β : ℝ) (L w : ℕ) : 0 ≤ worst N β L w := by
  apply Real.sSup_nonneg
  rintro _ ⟨μ, ν, hμ, hν, rfl⟩
  have hi : box L ⊆ box (L+w) := box_mono (Nat.le_add_right L w)
  exact Lateral.entropy_nonneg (hμ _ hi).window (hν _ hi).window

theorem tendsto_worst (N : ℕ+) (β : ℝ)
    (h : ∀ ε : ℝ, 0 < ε → ∃ w : ℕ, ∀ᶠ L in atTop,
      ∀ μ ν : ProbabilityMeasure (SpinConfiguration N),
        InRegion β (box (L+w)) μ → InRegion β (box (L+w)) ν →
          Lateral.entropy β (box L) μ ν ≤ ε * (L:ℝ)^2)
    {w : ℕ → ℕ} (hw : Tendsto w atTop atTop) :
    Tendsto (fun L => worst N β L (w L) / (L:ℝ)^2) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨d, hd⟩ := h (ε/2) (half_pos he)
  filter_upwards [hd, hw.eventually (eventually_ge_atTop d), eventually_gt_atTop 0]
    with L hL hdL hpos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (worst_nonneg _ _ _ _) (sq_nonneg _))]
  refine lt_of_le_of_lt ((div_le_iff₀ (by positivity)).mpr ?_) (half_lt_self he)
  refine Real.sSup_le ?_ (mul_nonneg (half_pos he).le (sq_nonneg _))
  rintro _ ⟨μ, ν, hμ, hν, rfl⟩
  have hi : box (L+d) ⊆ box (L+w L) := box_mono (Nat.add_le_add_left hdL L)
  exact hL μ ν (hμ.mono hi) (hν.mono hi)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
end
