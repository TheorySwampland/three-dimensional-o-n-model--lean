module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime.Power

/-! Size restrictions for the angular slope window and the cut at a small radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime

open Filter
open scoped Topology

variable {β t : ℝ}

theorem eventually_growth (β : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * C β t ≤ t ^ (-0.00001 : ℝ) := by
  filter_upwards [self_mem_nhdsWithin, (center_zero β (by norm_num : (0:ℝ) < 0.00001)).eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with t ht h
  have ht' : 0 < t := ht
  rw [Real.rpow_neg ht'.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos ht' _)]
  linarith only [h]

theorem eventually_floor (β : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Word.floorSize t ≤ Spot.size (C β t) := by
  filter_upwards [(center_top β).eventually_ge_atTop 1,
    (center_zero β (by norm_num : (0:ℝ) < 0.52)).eventually_le_const (by norm_num : (0:ℝ) < 1/1024)] with t hc h
  rw [Word.floorSize, Spot.size, le_div_iff₀ (by positivity)]
  linarith only [h]

theorem eventually_power (β : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), b t * C β t ^ 8 ≤ 1/256 := by
  filter_upwards [(center_b_zero β 8).eventually_le_const
    (by norm_num : (0:ℝ) < 1/256)] with t h
  rwa [mul_comm]

theorem window_zero (β : ℝ) :
    Tendsto (fun t => 65536 * (b t * (4 * (2 * C β t) + 1) +
      (b t * (2 * C β t) + 2 * R β t)^2)) (𝓝[>] 0) (𝓝 0) := by
  have h := (center_b_zero β 1).const_mul 2
  have hh := (((h.const_mul 4).add b_zero).add
    ((h.add ((R_zero β).const_mul 2)).pow 2)).const_mul 65536
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards with t
  ring

theorem eventually_window (β : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Difference.Window (b t) (2 * C β t) (R β t) := by
  have h₁ := b_zero.eventually_le_const (by norm_num : (0:ℝ) < 1/(2 * 512^4))
  have h₂ := (center_b_zero β 4).eventually_le_const
    (by norm_num : (0:ℝ) < 1/(2 * 4^4))
  filter_upwards [self_mem_nhdsWithin, (center_top β).eventually_ge_atTop 1,
    h₁, h₂, (window_zero β).eventually_le_const zero_lt_one] with t ht hc hh hk hz
  have hb := b_pos (show 0 < t from ht)
  refine ⟨hb, by positivity, by unfold R; positivity, ?_, ?_, hz⟩
  · linarith only [hh]
  linarith only [hk]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Regime
end
