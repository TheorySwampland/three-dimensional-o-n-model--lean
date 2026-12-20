module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Seam
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Scale

/-! Normalized seam errors in continuity/quenched.md, lines 29–33 and 80.
The surface estimate is divided by the volume times the marking rate.
The remaining denominator is the marking rate times the side length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter StatMech.FrontierA
open scoped Topology

def seamCost (β B : ℝ) (k : ℕ) : ℝ :=
  248 * |β| * ((box (chartRadius k + 1) \ box (chartRadius k)).card : ℝ) +
    2 * B * ((Fintype.card (DyadicTorus k) : ℝ) - (box (chartRadius k + 1)).card)

theorem eventually_seamCost_bound (β : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    ∀ᶠ k in atTop, 0 ≤ seamCost β B k ∧
      seamCost β B k ≤ (248 * |β| + 2 * B) * (32 * (isingDyadicSide k : ℝ)^2) := by
  filter_upwards [eventually_injOn_chart, eventually_chart_bound] with k hi hs
  have hc := ((box (chartRadius k + 1)).image (dyadicProjection k)).card_le_univ
  rw [Finset.card_image_of_injOn (hi.mono (subset_neighborhood _))] at hc
  have hd : 0 ≤ (Fintype.card (DyadicTorus k) : ℝ) - (box (chartRadius k + 1)).card :=
    sub_nonneg.mpr (Nat.cast_le.mpr hc)
  unfold seamCost
  refine ⟨by positivity, le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))⟩
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hd) (by positivity))
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Nat.cast_nonneg _)) (by positivity))

theorem tendsto_seamCost (β : ℝ) {B : ℝ} (hB : 0 ≤ B) :
    Tendsto (fun n => seamCost β B (outer n) / (rate n * Fintype.card (DyadicTorus (outer n))))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun n =>
      ((248 * |β| + 2 * B) * 32) / (rate n * (isingDyadicSide (outer n) : ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_rate_mul_outer
  have hs := tendsto_outer.eventually (eventually_seamCost_bound β hB)
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hs] with n hn
    exact div_nonneg hn.1 (mul_nonneg (rate_pos n).le (Nat.cast_nonneg _))
  · filter_upwards [hs] with n hn
    refine (div_le_div_of_nonneg_right hn.2
      (mul_nonneg (rate_pos n).le (Nat.cast_nonneg _))).trans_eq ?_
    rw [card_dyadic_torus, Nat.cast_pow]
    have hL : 0 < (isingDyadicSide (outer n) : ℝ) := Nat.cast_pos.mpr (isingDyadicSide_pos _)
    have hr := rate_pos n
    field_simp

theorem tendsto_chart_density :
    Tendsto (fun n => ((box (chartRadius (outer n)+1)).card : ℝ) /
      Fintype.card (DyadicTorus (outer n))) atTop (𝓝 1) := by
  have ht := ((tendsto_seamCost 0 (B := 1/2) (by norm_num)).mul
    (tendsto_nhdsWithin_iff.mp tendsto_rate).1).const_sub 1
  rw [zero_mul, sub_zero] at ht
  refine ht.congr fun n => ?_
  have hr := rate_pos n
  have hv : 0 < (Fintype.card (DyadicTorus (outer n)) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  simp only [seamCost, abs_zero, mul_zero, zero_mul, zero_add]
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
