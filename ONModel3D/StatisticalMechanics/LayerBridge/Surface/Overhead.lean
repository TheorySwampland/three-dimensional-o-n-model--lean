module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Thin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-! The total cost of discarding the edge strips and removing all six
side walls at area scale, os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter
open scoped Topology

theorem tendsto_overhead (β : ℝ) (b : ℕ) (r : Fin 3 → ℕ) :
    Tendsto (fun L => (2 * (24 * |β| * ((boundary L \ retained L b r).card : ℝ)) +
      ∑ i, 2 * (panel L b r i).expense β) / (L : ℝ)^2) atTop (𝓝 0) := by
  have hd := ((tendsto_discarded b r).const_mul (24 * |β|)).const_mul 2
  have hw := tendsto_finsetSum Finset.univ fun (i : Side) _ =>
    (tendsto_expense β b r i).const_mul 2
  simpa only [add_div, Finset.sum_div, mul_div_assoc, mul_zero, Finset.sum_const_zero,
    add_zero] using hd.add hw

theorem side_sum_le (L b : ℕ) (hL : 0 < L) (r : Fin 3 → ℕ) (f : Side → ℝ)
    {ε : ℝ} (he : 0 ≤ ε) (h : ∀ i, f i ≤ ε * ((panel L b r i).base.card : ℝ)) :
    (∑ i, f i) ≤ 54 * ε * (L : ℝ)^2 := by
  refine (Finset.sum_le_card_nsmul Finset.univ f (ε * (9 * (L : ℝ)^2)) fun i _ =>
    (h i).trans (mul_le_mul_of_nonneg_left (panel_area_le b L hL r i) he)).trans_eq ?_
  rw [Finset.card_univ, show Fintype.card Side = 6 by decide, nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
