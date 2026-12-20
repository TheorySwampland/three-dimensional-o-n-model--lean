module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.ChargeBorder
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Area

/-! Fix the tile radius before taking the large-face limit. Both errors
are uniform in the height and the two input laws, os/vector/surface.md,
lines 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter MeasureTheory LayerChain
open scoped Topology

variable {N : ℕ+} {β : ℝ}

theorem eventually_tiling (k : Fin 3) (hβ : 0 ≤ β) (r : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℕ, ∀ᶠ L in atTop, ∀ (t : ℤ) (μ ν : ProbabilityMeasure (SpinConfiguration N)),
      |charge k (face k L) hβ r t μ ν -
        (∑ x ∈ face k (radius b (index b L)), charge k (face k b) hβ r t
          (translate x μ) (translate x ν)) / ((face k b).card : ℝ)| ≤ ε * (face k L).card := by
  have hr := (tendsto_rim_div_area k).const_mul (4 * tileCost β r)
  rw [mul_zero] at hr
  obtain ⟨b, hb⟩ := (hr.eventually_lt_const (half_pos hε)).exists
  rw [← mul_div_assoc, div_lt_iff₀ (area_pos k b)] at hb
  refine ⟨b, ?_⟩
  have ht := (tendsto_border k b).const_mul (12 * tileCost β r)
  rw [mul_zero] at ht
  filter_upwards [eventually_ge_atTop (2*b), ht.eventually_lt_const (half_pos hε)]
    with L hL he t μ ν
  rw [← mul_div_assoc, div_lt_iff₀ (area_pos k L)] at he
  have hl := (index_bounds b L hL).1
  have hs : ((face k (radius b (index b L))).card : ℝ) ≤ (face k L).card :=
    Nat.cast_le.mpr (Finset.card_le_card (face_mono k (by omega)))
  rw [area_tile, Nat.cast_mul] at hs
  refine (charge_tiling k b L (index b L) hl hβ r t μ ν).trans ?_
  have hc := mul_le_mul_of_nonneg_left hb.le
    (Nat.cast_nonneg (α := ℝ) (centers k b (index b L)).card)
  rw [mul_left_comm _ (ε / 2)] at hc
  have hi := hc.trans (mul_le_mul_of_nonneg_left hs (half_pos hε).le)
  exact (add_le_add he.le hi).trans_eq (by rw [← add_mul, add_halves])

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
