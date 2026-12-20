module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.FaceAverage
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Offset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The untiled part of a square and the fixed-width strip along its
boundary have vanishing relative area, os/vector/surface.md, lines 42–52. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter LayerChain
open scoped Topology

theorem tendsto_inner (b : ℕ) :
    Tendsto (fun L => radius b (index b L)) atTop atTop :=
  (tendsto_radius b).comp (tendsto_index b)

theorem tendsto_border (k : Fin 3) (b : ℕ) :
    Tendsto (fun L => (((face k L).card : ℝ) - (face k (radius b (index b L))).card) /
      (face k L).card) atTop (𝓝 0) := by
  have hm {m n : ℕ} (h : m ≤ n) : ((face k m).card : ℝ) ≤ (face k n).card :=
    Nat.cast_le.mpr (Finset.card_le_card (face_mono k h))
  refine squeeze_zero' ?_ ?_ ((tendsto_face_collar k (3*b)).comp (tendsto_inner b))
  · filter_upwards [eventually_ge_atTop (2*b)] with L hL
    have := (index_bounds b L hL).1
    exact div_nonneg (sub_nonneg.mpr (hm (by omega))) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop (2*b)] with L hL
    obtain ⟨hl, hu⟩ := index_bounds b L hL
    dsimp only [Function.comp_apply]
    have hi := hm (show radius b (index b L) ≤ L by omega)
    have hj := hm hu
    exact div_le_div₀ (sub_nonneg.mpr (hi.trans hj)) (sub_le_sub hj le_rfl) (area_pos k _) hi

theorem tendsto_thin (k : Fin 3) (b : ℕ) :
    Tendsto (fun L => (((face k L).card : ℝ) - (face k (L-b)).card) / (L : ℝ)^2)
      atTop (𝓝 0) := by
  have hp (c : ℝ) : Tendsto (fun L : ℕ => (2 + c / L)^2) atTop (𝓝 (2^2)) := by
    simpa only [add_zero] using ((tendsto_const_div_atTop_nhds_zero_nat c).const_add 2).pow 2
  have h := (hp 1).sub (hp (1 - 2 * b))
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop b, eventually_gt_atTop 0] with L hb hL
  have hn : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  rw [face_card, face_card, Nat.cast_pow, Nat.cast_pow]
  push_cast [Nat.cast_sub hb]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
