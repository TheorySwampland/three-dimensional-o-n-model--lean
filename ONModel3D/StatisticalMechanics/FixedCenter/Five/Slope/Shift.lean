module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Base
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Discard
import Mathlib.Tactic.FieldSimp

/-! The ratio of the true shifted density to the ordinary one at a fixed
exterior table. The second layer cancels, leaving only the first series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope

open MeasureTheory Set Real
open Split (plus plus_weight base base_weight)
open Angular (Z slope coeff)
open Moderate.Exchange (tableRatio)

local notation "U" => Set.Icc (0 : ℝ) 1

namespace Slice

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (S : Slice V E) (t : E → ℝ)
  {w : V → ℝ}

def constant (w : V → ℝ) :=
  (normal S.d (base S.u S.v S.J S.d) w S.i / normal S.d (plus S.u S.v S.J t S.d) w S.i) *
    (S.part 0 w 0)⁻¹

def num (w : V → ℝ) (r : ℝ) := S.constant t w * S.part t w r

def coeffs (w : V → ℝ) := S.series t w (S.constant t w)

def shifted (w : V → ℝ) := density S.d (plus S.u S.v S.J t S.d) w S.i

def ratioShift (w : V → ℝ) := quotient (S.num t w) (S.den w)

def rateShift (w : V → ℝ) :=
  rate (S.num t w) (fun r => S.grad t w r * S.num t w r) (S.den w) (S.grad 0 w)

def ratioLow (w : V → ℝ) (K : ℕ) := quotient (low (S.coeffs t w) K) (S.den w)

def rateLow (w : V → ℝ) (K : ℕ) :=
  rate (low (S.coeffs t w) K) (lowSlope (S.coeffs t w) K) (S.den w) (S.grad 0 w)

theorem constant_pos (hw : w ∈ Icc 0 S.d) : 0 < S.constant t w :=
  mul_pos (div_pos (normal_pos S.box (base_weight _ _ _ _) hw _)
    (normal_pos S.box (plus_weight _ _ S.net.strength _ _) hw _))
    (inv_pos.mpr (S.part_pos _ _ _))

theorem num_pos (hw : w ∈ Icc 0 S.d) (r : ℝ) : 0 < S.num t w r :=
  mul_pos (S.constant_pos t hw) (S.part_pos _ _ _)

theorem num_expansion (hw : w ∈ Icc 0 S.d) :
    Expansion (S.coeffs t w) (S.num t w) (fun r => S.grad t w r * S.num t w r) :=
  S.expansion t hw (S.constant_pos t hw).le

theorem ratioShift_pos (hw : w ∈ Icc 0 S.d) (r : ℝ) : 0 < S.ratioShift t w r :=
  div_pos (S.num_pos t hw _) (S.den_pos _ _)

theorem shifted_eq (hw : w ∈ Icc 0 S.d) (r : ℝ) :
    S.shifted t w r = S.ratioShift t w r * S.plain w r := by
  have hm := normal_pos S.box (base_weight S.u S.v S.J _) hw S.i
  have hp := S.part_pos 0 w 0
  have hr := S.part_pos 0 w r
  have he : S.part t w r = S.part 0 w r * tableRatio S.u S.v S.J t (line S.d w S.i r) := by
    rw [part, part, Angular.Z_zero, Z]
  rw [shifted, plain, density, density, ratioShift, quotient, num, den, constant, he]
  change base _ _ _ _ _ * tableRatio _ _ _ _ _ / _ = _
  field_simp

theorem shifted_ratio (hw : w ∈ Icc 0 S.d) :
    Ratio (ceiling S.D) (S.shifted t w) (S.plain w) (S.ratioShift t w) :=
  S.ratio hw (plus_weight _ _ S.net.strength _ _) hw (fun _ _ => S.shifted_eq t hw _)

theorem rateShift_eq (w : V → ℝ) (r : ℝ) :
    S.d S.i * gain S.u S.v S.J t (line S.d w S.i r) S.i * S.ratioShift t w r =
      S.rateShift t w r := by
  rw [rateShift, rate_eq, ratioShift, grad, grad, gain, mul_sub]

theorem rateShift_nonneg (hw : w ∈ Icc 0 S.d) (r : ℝ) (hr : r ∈ U) :
    0 ≤ S.rateShift t w r := by
  rw [← S.rateShift_eq]
  exact mul_nonneg (mul_nonneg (S.box.pos _).le
    (sub_nonneg.mpr (Angular.slope_shift S.net _ (S.nonneg hw hr) _))) (S.ratioShift_pos t hw _).le

theorem shifted_whole (hw : w ∈ Icc 0 S.d) :
    Cut (S.ratioShift t w) (S.rateShift t w) (S.ratioShift t w) (S.rateShift t w) 0 :=
  Cut.whole (regular_quotient (S.regular_scaled _ hw _) (S.den_regular hw)
    (S.grad_cont _ _).continuousOn (fun _ _ => S.den_pos _ _))
    (fun _ _ => S.ratioShift_pos t hw _) (S.rateShift_nonneg t hw)

theorem shift_gap (hw : w ∈ Icc 0 S.d) :
    mean S.d (base S.u S.v S.J S.d) w S.i ≤ mean S.d (plus S.u S.v S.J t S.d) w S.i :=
  sub_nonneg.mp ((S.shifted_ratio t hw).gap_nonneg (S.shifted_whole t hw))

theorem shifted_approx (hw : w ∈ Icc 0 S.d) (K : ℕ) :
    QuotientBound (K+K) (ceiling S.D) (ceiling S.D * exp (-K))
      (S.ratioLow t w K) (S.rateLow t w K) := by
  have hm := majorant_le S.D
  have hc := zero_le_one.trans (one_le_ceiling S.D)
  refine quotient_bound (fun x hx => ?_) ((S.den_approx hw K).mono
    (Nat.le_add_right K K) (mul_le_mul_of_nonneg_right hm (exp_pos _).le)) ?_
  · obtain ⟨hl,hu,hv⟩ := S.den_bound hw hx
    exact ⟨hl,hu.trans hm,hv.trans hm⟩
  · exact (Approx.exact_poly _ (low_degree _ K)).mono (Nat.le_add_right K K)
      (mul_nonneg hc (exp_pos _).le)

end Slice

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope
end
