module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge.Frame
import Mathlib.Tactic.FieldSimp

/-! A signed conditional mean on each endpoint pays for changes of the
ordinary slopes in both planes on every ordered pair of tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge

open Set Real
open Angular (slope)
open Slope (mean)

namespace Frame

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (G : Frame V E)
  {x y : V → ℝ}

def change (x y : V → ℝ) (i : V) : ℝ :=
  |slope G.u G.v G.J 0 x i - slope G.u G.v G.J 0 y i|

theorem change_nonneg (x y : V → ℝ) (i : V) : 0 ≤ G.change x y i := abs_nonneg _

theorem change_le (hx : x ∈ Icc 0 G.d) (hy : y ∈ Icc 0 G.d) (i : V) :
    G.change x y i ≤ G.D ^ 2 / 2 := by
  rw [change, abs_le]
  constructor <;> linarith only [Angular.slope_le G.net (G.unit_mem hx) i,
    Angular.slope_le G.net (G.unit_mem hy) i, Angular.slope_nonneg G.net 0 hx.1 i,
    Angular.slope_nonneg G.net 0 hy.1 i]

theorem mean_complement (hx : x ∈ Icc 0 G.d) (i : V) :
    mean G.d G.M (G.d-x) i = 1 - mean G.d G.M x i := by
  have h := Slope.mean_flip G.box G.flat hx i
  simpa only [M, Split.base_flip] using h

theorem mark_pair (x : V → ℝ) (hy : y ∈ Icc 0 G.d) (i : V) :
    G.mark x i + G.mark (G.d-y) i = (x i - y i) / G.d i +
      (mean G.d G.M x i - mean G.d G.M y i) + 2 * exp (-G.K) := by
  rw [mark, mark, G.mean_complement hy, Pi.sub_apply, sub_div, div_self (G.box.pos i).ne', sub_div]
  ring

theorem ordinary_large (hx : x ∈ Icc 0 G.d) (hy : y ∈ Icc 0 G.d) (hxy : y ≤ x) (i : V) :
    G.change x y i ^ G.ℓ ≤ G.C / 2 * poly G.K * G.d i ^ (-G.ℓ) *
      (G.mark x i + G.mark (G.d-y) i) := by
  have hm := sub_nonneg.mpr (Slope.plain_mono G.net G.box hx hy hxy i)
  have hs := Slope.plain_slope G.net G.box hx hy hxy i G.K
  rw [level_eq, add_zero] at hs
  have he := G.bound.ordinary_le G.hl G.K (G.box.pos i) (G.box.small i) hm
    (sub_nonneg.mpr (hxy i)) (G.change_nonneg x y i) (G.change_le hx hy i) hs
  rw [G.mark_pair x hy i]
  have hc := G.bound.pos
  have hp := poly_pos G.K
  have hd := G.box.pos i
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact add_le_add le_rfl (le_mul_of_one_le_left (exp_pos _).le (by norm_num))

theorem ordinary_half (hx : x ∈ Icc 0 G.d) (hy : y ∈ Icc 0 G.d) (hxy : y ≤ x) (i : V) :
    G.change x y i ^ G.ℓ ≤ (G.basic x i + G.basic (G.d-y) i) / 2 := by
  unfold basic
  split
  · exact (G.ordinary_large hx hy hxy i).trans_eq (by ring)
  · exact ((rpow_le_rpow (G.change_nonneg _ _ _) (G.change_le hx hy i) G.pos.le).trans
      G.bound.ordinary).trans_eq (by ring)

theorem ordinary_pair (hx : x ∈ Icc 0 G.d) (hy : y ∈ Icc 0 G.d) (hxy : y ≤ x) (i : V) :
    G.change x y i ^ G.ℓ + G.change (G.d-y) (G.d-x) i ^ G.ℓ ≤
      G.basic x i + G.basic (G.d-y) i := by
  have h := G.ordinary_half (G.flip_mem hy) (G.flip_mem hx) (sub_le_sub le_rfl hxy) i
  rw [sub_sub_cancel] at h
  linarith only [h, G.ordinary_half hx hy hxy i]

theorem ordinary_price (hx : x ∈ Icc 0 G.d) (hy : y ∈ Icc 0 G.d) (hxy : y ≤ x) (i : V) :
    G.change x y i ^ G.ℓ + G.change (G.d-y) (G.d-x) i ^ G.ℓ ≤
      G.price 1 x i + G.price 1 (G.d-y) i := by
  obtain ⟨h1,h2⟩ := G.keep hx i
  obtain ⟨h3,h4⟩ := G.keep (G.flip_mem hy) i
  rw [price, price, piece, piece, one_rpow]
  linarith only [h2, h4, rpow_nonneg h1 G.ℓ, rpow_nonneg h3 G.ℓ,
    rpow_nonneg (G.change_nonneg x y i) G.ℓ,
    rpow_nonneg (G.change_nonneg (G.d-y) (G.d-x) i) G.ℓ, G.ordinary_pair hx hy hxy i]

end Frame

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Charge
end
