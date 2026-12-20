module

public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Area
public import ONModel3D.StatisticalMechanics.LayerBridge.Surface.Geometry
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The discarded edge strips and the side-wall costs vanish at area
scale for each fixed choice of thicknesses, os/vector/surface.md, lines 54–64. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface

open Filter LayerChain Prism
open scoped Topology

private theorem discarded_le {L : ℕ} (hL : 0 < L) (b : ℕ) (r : Fin 3 → ℕ) :
    ((boundary L \ retained L b r).card : ℝ) ≤
      ∑ i : Side, (((face i.1 L).card : ℝ) - (face i.1 (L-b)).card) := by
  let A (i : Side) := level i.1 (face i.1 L) (position L i)
  let D (i : Side) := A i \ (panel L b r i).center
  have hs : boundary L \ retained L b r ⊆ Finset.univ.biUnion D := by
    intro x hx
    obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp (boundary_subset hL hx)
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_sdiff.mpr
      ⟨hxi, fun h => hn (Finset.mem_biUnion.mpr ⟨i, hi, h⟩)⟩⟩
  refine (Nat.cast_le (α := ℝ) |>.mpr ((Finset.card_le_card hs).trans
    Finset.card_biUnion_le)).trans_eq ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsub : (panel L b r i).center ⊆ A i := by
    rw [panel_center]
    exact fun _ hx => mem_level.mpr (face_mono _ (Nat.sub_le _ _) (mem_level.mp hx))
  rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub), panel_center]
  simp only [A, level, move, Finset.card_map]

theorem tendsto_discarded (b : ℕ) (r : Fin 3 → ℕ) :
    Tendsto (fun L => ((boundary L \ retained L b r).card : ℝ) / (L : ℝ)^2) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun (i : Side) _ => tendsto_thin i.1 b
  simp only [Finset.sum_const_zero, ← Finset.sum_div] at ht
  refine squeeze_zero' (Eventually.of_forall fun _ =>
    div_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_ ht
  filter_upwards [eventually_gt_atTop 0] with L hL
  exact div_le_div_of_nonneg_right (discarded_le hL b r) (sq_nonneg _)

theorem tendsto_expense (β : ℝ) (b : ℕ) (r : Fin 3 → ℕ) (i : Side) :
    Tendsto (fun L => (panel L b r i).expense β / (L : ℝ)^2) atTop (𝓝 0) := by
  let C := 12 * |β| * ((2 * r i.1 + 1 : ℕ) : ℝ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine squeeze_zero' ?_ ?_ (tendsto_const_div_atTop_nhds_zero_nat (C * 16))
  · exact Eventually.of_forall fun L => div_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Nat.cast_nonneg _)) (sq_nonneg _)
  filter_upwards [eventually_gt_atTop 0] with L hL
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr hL
  simp only [Panel.expense, panel, wall_card, Nat.cast_mul, rim_card, ← mul_assoc]
  rw [div_le_div_iff₀ (sq_pos_of_pos hp) hp]
  have h₁ : (1 : ℝ) ≤ L := Nat.one_le_cast.mpr hL
  have h₂ : ((L-b : ℕ) : ℝ) ≤ L := Nat.cast_le.mpr (Nat.sub_le _ _)
  calc
    _ = C * (8 * (((L-b : ℕ) : ℝ) + 1)) * L := by unfold C; push_cast; ring
    _ ≤ C * (16 * L) * L := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [h₁,h₂]) hC) hp.le
    _ = C * 16 * (L : ℝ)^2 := by ring

theorem panel_area_le (b L : ℕ) (hL : 0 < L) (r : Fin 3 → ℕ) (i : Side) :
    (((panel L b r i).base).card : ℝ) ≤ 9 * (L : ℝ)^2 := by
  simp only [Panel.base, panel, face_card]
  have h : (2 * (L-b) + 1)^2 ≤ 9 * L^2 := by
    rw [show (9 : ℕ) = 3^2 by decide, ← mul_pow]
    exact Nat.pow_le_pow_left (by omega) _
  exact_mod_cast h

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Surface
end
