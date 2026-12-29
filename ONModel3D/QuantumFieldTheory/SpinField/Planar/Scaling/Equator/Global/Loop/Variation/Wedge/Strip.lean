module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Slot.Step.Jump.Depth.Secant
public import UniqueCFT.Entropy.Loop.Corner.RightAngle
public import UniqueCFT.Entropy.Loop.TorqueFlux
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Compare a unit increment to the secant from the same base to a
remote endpoint. The wing is charged once, uniformly in that endpoint. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge

open Filter Set MeasureTheory
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Arm.Slot.Step.Jump

variable {S : Finset Sweep.Site → ℝ} {M K R : ℝ}

theorem strip (hs : StripEntropy S M) (hf : Inner.FlipInvariant S) (he : ExteriorDecay S)
    (hk : 0 ≤ K) (hh : Step.HalfBound S K) (hr : 1 ≤ R) :
    stripCost S (2*R) (5*R+1) - stripCost S (2*R) (5*R) ≤
      stripCeiling S + excess S R (8*R)/R := by
  have hR : 0 < R := zero_lt_one.trans_le hr
  have hl : 0 < 5*R := mul_pos (by norm_num) hR
  have ht := Shoulder.Corner.flatRead_integral_limit hs hf he hk hh
  have hb : BddAbove (stripRate S '' Ioi 0) := by
    refine ⟨2 * ∫ x in Ioi 0, Shoulder.Corner.Lo S (Real.pi/2) x,?_⟩
    rintro _ ⟨w,hw,rfl⟩
    refine ge_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop w] with t ht'
    exact hs.monotone hw ((show 0 < w from hw).trans_le ht') ht'
  have hc := stripGap_nonneg hb (mul_pos two_pos hR)
  unfold stripGap at hc
  let f := stripCost S (2*R)
  let D := f (5*R+1) - f (5*R) - excess S R (8*R)/R
  suffices D ≤ stripRate S (2*R) by
    unfold D f at this
    linarith only [this,hc]
  have hw (v : ℝ) (hv : 0 < v) : D * v ≤ f (5*R+v) - f (5*R) := by
    have h := Depth.wing hs hR hR (l := 5*R) (by linarith only [hR])
      (by linarith only [hR]) one_pos hv.le
    rw [Inner.Polygon.stripWing,one_div,inv_mul_eq_div,
      show 5*R+1+v = 5*R+v+1 by ring] at h
    have hd := Depth.secant (Depth.concave hs (2*R)) hl hv one_pos
    unfold D f
    linarith only [hd,mul_le_mul_of_nonneg_right h hv.le]
  have ha := Flux.strip_limit hs.submod hs.translate hs.nonneg hs.site hR hl
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have h₁ := (((tendsto_const_nhds (x := 5*R)).sub
    ((tendsto_const_nhds (x := 5*R)).div_atTop hn)).const_mul D)
  have h₂ := ha.sub ((tendsto_const_nhds (x := f (5*R))).div_atTop hn)
  rw [sub_zero] at h₁ h₂
  apply le_of_mul_le_mul_right _ hl
  rw [mul_comm (stripRate S _)]
  refine le_of_tendsto_of_tendsto h₁ h₂ ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 1)] with n h
  have hn' : 0 < (n : ℝ) := zero_lt_one.trans h
  have hi := hw (5*R*n - 5*R) (sub_pos.mpr (lt_mul_of_one_lt_right hl h))
  rw [add_sub_cancel] at hi
  have hj := div_le_div_of_nonneg_right hi hn'.le
  rw [mul_div_assoc,sub_div,sub_div,mul_div_cancel_right₀ _ hn'.ne'] at hj
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation.Wedge
