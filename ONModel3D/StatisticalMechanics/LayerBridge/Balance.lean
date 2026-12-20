module

public import ONModel3D.StatisticalMechanics.LayerBridge.Rim
import Mathlib.Tactic.Linarith

/-! Passing to large tiled sections and then testing with both signs,
ising-ii/lateral.md, lines 46–55 and 75–79. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge

open Filter LayerChain
open scoped Topology

theorem balance {k : Fin 3} {x C K ε : ℝ} (hc : 0 < C) (he : 0 ≤ ε) (b : ℕ)
    (h : ∀ᶠ m in atTop, ∃ j : ℕ, ((face k (radius b m)).card : ℝ) ≤ C * j ∧
      (j : ℝ) * x ≤ K * rim k (radius b m) + ε * (face k (radius b m)).card) :
    x ≤ C * ε := by
  rcases le_total x 0 with hx | hx
  · exact hx.trans (mul_nonneg hc.le he)
  have ht := (tendsto_rim_div_area k).comp (tendsto_radius b)
  have hl := ((ht.const_mul K).add_const ε).const_mul C
  rw [mul_zero, zero_add] at hl
  refine ge_of_tendsto hl ?_
  filter_upwards [h] with m hm
  obtain ⟨j, hj, hcost⟩ := hm
  have hp := area_pos k (radius b m)
  apply le_of_mul_le_mul_right _ hp
  simp only [Function.comp_apply]
  rw [mul_assoc C, add_mul, mul_assoc K, div_mul_cancel₀ _ hp.ne']
  exact (mul_le_mul_of_nonneg_left hj hx).trans
    ((mul_comm x _).trans_le (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hcost hc.le))

theorem zero_of_quadratic {x K δ : ℝ} (hδ : 0 < δ)
    (h : ∀ t : ℝ, |t| ≤ δ → t * x ≤ K * t^2) : x = 0 := by
  have ht : Tendsto (fun t : ℝ => K * t) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using hi.const_mul K
  refine abs_nonpos_iff.mp (ge_of_tendsto ht ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with t (hp : 0 < t) (hu : t < δ)
  have h₁ := h t (by rw [abs_of_pos hp]; exact hu.le)
  have h₂ := h (-t) (by rw [abs_neg, abs_of_pos hp]; exact hu.le)
  exact abs_le.mpr ⟨le_of_mul_le_mul_left (by linarith only [h₂]) hp,
    le_of_mul_le_mul_left (by linarith only [h₁]) hp⟩

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge
