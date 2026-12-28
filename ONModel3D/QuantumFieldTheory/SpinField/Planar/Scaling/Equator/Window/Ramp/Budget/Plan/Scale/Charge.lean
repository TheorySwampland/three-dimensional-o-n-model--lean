module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Turn.Withdraw
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The exceptional-event cost and the Fisher cost of the two omitted
panels fit the same deterministic allowance at each active level. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid

open Finset StatisticalMechanics Scale Budget.Geometry
open NonGaussian (boxSum)

variable {ν : State} {R : ℕ} {N U B u C d β F J : ℝ} {t : Grid ν R N} {i : ℕ}
    {W T : Finset Site} {ω : t.Ω W} {b : ↥(t.B W)}

include t in
private theorem eight : 8 ≤ N :=
  t.large.trans (Real.rpow_le_self_of_one_le t.size.one (by linarith only [t.size.small]))

theorem bad_probability (t : Grid ν R N) (hβ : β ≤ 1/N^48) : β ≤ 1/25 := by
  have hn := eight (t := t)
  refine hβ.trans (one_div_le_one_div_of_le (by norm_num) ?_)
  exact (show 25 ≤ (8:ℝ)^2 by norm_num).trans
    ((pow_le_pow_left₀ (by norm_num) hn 2).trans (pow_le_pow_right₀ t.size.one (by norm_num)))

theorem bad_price (t : Grid ν R N) (hc : C ≤ N^10) (hd : d ≤ 5) (hβ : β ≤ 1/N^48) (hB : 1 ≤ B) :
    (C + d) * Real.sqrt β ≤ B / N^9 := by
  have hn := t.size.base
  have h₈ := eight (t := t)
  have h₁ : C + d ≤ N^11 := by
    rw [pow_succ]
    have h₁₀ : 1 ≤ N^10 := one_le_pow₀ t.size.one
    nlinarith only [h₈,hc,hd,h₁₀]
  have h₂ : Real.sqrt β ≤ 1/N^24 := by
    refine (Real.sqrt_le_sqrt hβ).trans_eq ?_
    rw [show 1 / N^48 = (1/N^24)^2 by field_simp,Real.sqrt_sq (by positivity)]
  refine (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) (by positivity)).trans ?_
  rw [show N^11 * (1/N^24) = 1/N^13 by field_simp]
  exact div_le_div₀ (zero_le_one.trans hB) hB (by positivity)
    (pow_le_pow_right₀ t.size.one (by norm_num))

theorem Prepared.withdraw_price (p : t.Prepared U B) (hi : i < t.f) (hb : b ∈ t.selected ω)
    (ht : T ⊆ t.withdraw (location t.r ω b) i) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν t.α R t.r) (hF : 0 ≤ F) :
    T.card * u * (F * (boxSum ν (t.reopen i) / ((t.reopen i : ℝ)+1)^3)) ≤
      125 * U * F * t.C * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) := by
  have h := t.resolution.level t.stop hi
  exact (h.fisher t.stop (Past.height_mono t hi.le) t.ratio (by norm_num) p.room
    p.nonneg (by norm_num) hF hu hz ((Nat.cast_le.mpr (card_le_card ht)).trans
      (t.withdraw_card hi hb)) p.price).2

theorem Prepared.pair_price (p : t.Prepared U B) (hi : i < t.f) (hb : b ∈ t.selected ω)
    (ht : T ⊆ t.withdraw (location t.r ω b) i) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν t.α R t.r) (hF : 0 ≤ F) (hc : 500 * U * F * t.C ≤ B) :
    2 * (T.card * u * (F * (1+1) * (boxSum ν (t.reopen i) / ((t.reopen i : ℝ)+1)^3))) ≤
      B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) := by
  have h := p.withdraw_price hi hb ht hu hz hF
  have hw := mul_le_mul_of_nonneg_right hc (t.whiteCost_nonneg 1024 i)
  linarith only [h,hw]

theorem Prepared.ratio_price (p : t.Prepared U B) (hi : i < t.f) (hb : b ∈ t.selected ω)
    (ht : T ⊆ t.withdraw (location t.r ω b) i) (hu : 0 ≤ u)
    (hz : u ≤ U * whitePrice ν t.α R t.r) (hF : 0 ≤ F) (hc : 500 * U * F * t.C ≤ B)
    (hj : 0 ≤ J) :
    T.card * u * (F * (boxSum ν (t.reopen i) / ((t.reopen i : ℝ)+1)^3)) *
      (N^(tolerance t.α/4) * J + 1/N^6) ≤
    B * whiteCost ν R t.r N t.α (step t.J) 1024 (t.height i) *
      (N^(tolerance t.α/4) * J + 1/N^6) := by
  have hn := t.size.base
  have hU := p.nonneg
  have hC := t.resolution.growth.constant_pos
  refine mul_le_mul_of_nonneg_right ((p.withdraw_price hi hb ht hu hz hF).trans
    (mul_le_mul_of_nonneg_right (le_trans ?_ hc) (t.whiteCost_nonneg 1024 i))) (by positivity)
  linarith only [show 0 ≤ U * F * t.C by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Grid
