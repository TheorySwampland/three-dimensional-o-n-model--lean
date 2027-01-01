module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Logarithmic height throughout the patch differs by at most one
from the profile frozen at its center. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile

open Filter MeasureTheory Real Set Metric
open QFTInfra.Foundation (Point radius)
open Source.Motion
open Source.Gate (Data mark parameters ratio coeff polynomial denom depth depth_pos
  safe safe_eq safe_pos fixed factor factor_pos)
open scoped ContDiff Topology

variable {t s u A B : ℝ} {x y z v p : Point 2}

def location (P : Tile) (v y : Point 2) :=
  mark P.s P.u (P.source v) + ratio P.t P.s P.u (P.source v) • y

variable {P : Tile} (e : Patch P B)
include e

omit e in
theorem location_zero (y : Point 2) : location P 0 y =
    mark P.s P.u P.center + ratio P.t P.s P.u P.center • y := by
  simp [location,Tile.source]

theorem ratio_change (v : Point 2) :
    ratio P.t P.s P.u (P.source v) = dilation P v * ratio P.t P.s P.u P.center := by
  have hu := U_pos e.curve.le P.center P.u
  have hv := U_pos e.curve.le (P.source v) P.u
  unfold dilation Source.Gate.ratio
  field_simp

theorem deviation (hv : ‖v‖ ≤ 1) (hs : B = Source.Gate.scale P.t P.s P.u P.center)
    (y : Point 2) :
    ‖location P v y-location P 0 y‖ ≤ depth (location P 0 y)/25 := by
  let r := √P.s*P.u
  have hr : 0 ≤ r := mul_nonneg (sqrt_nonneg _) e.time.1
  have he : location P v y-location P 0 y =
      (r*P.side) • v + (dilation P v-1) • location P 0 y -
        (dilation P v-1) • r • P.center := by
    rw [location_zero (P := P),location,ratio_change e,Source.Gate.mark,Source.Gate.mark,
      Tile.source,smul_add,smul_smul (√P.s*P.u),← smul_smul (dilation P v)]
    unfold r
    rw [smul_add,sub_smul,sub_smul,one_smul,one_smul]
    abel
  have ht : r*P.side ≤ 1/1000 := narrow e hs
  rw [he]
  refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hr e.positive.le),
    abs_of_nonneg hr]
  unfold Source.Gate.depth
  linarith only [ht,mul_le_of_le_one_right (mul_nonneg hr e.positive.le) hv,
    mul_le_mul_of_nonneg_left (relative_bound e hv) hr,
    mul_le_mul_of_nonneg_right (relative_small e hv) (norm_nonneg (location P 0 y)),
    norm_nonneg (location P 0 y)]

theorem height (hv : ‖v‖ ≤ 1) (hs : B = Source.Gate.scale P.t P.s P.u P.center)
    (y : Point 2) :
    |lengthLog P.t P.s (P.source v) P.u y - lengthLog P.t P.s P.center P.u y| ≤ 1 := by
  let q (v : Point 2) := 1+Source.quadratic (location P v y)
  have hh := relative (show |dilation P v - 1| ≤ 1/25 from
    (relative_small e hv).trans (by norm_num)) (deviation e hv hs y)
  have hu := U_pos e.curve.le P.center P.u
  have hw := U_pos e.curve.le (P.source v) P.u
  have hd : 0 < dilation P v := div_pos hu hw
  have h₁ : 0 < q v := positive _
  have h₂ : 0 < q 0 := positive _
  have h₃ : |q v - dilation P v * q 0| ≤ dilation P v * q 0/2 := by
    have he : 39/40 ≤ dilation P v := by linarith only [(abs_le.mp (relative_small e hv)).1]
    change |q v - dilation P v * q 0| ≤ 12/25*q 0 at hh
    linarith only [hh,mul_le_mul_of_nonneg_right he h₂.le,h₂]
  have hf := log_comparison h₁ (mul_pos hd h₂) h₃
  have ha : lengthLog P.t P.s (P.source v) P.u y =
      P.t+log (U P.s (P.source v) P.u) + log (q v) := by
    apply exp_injective
    rw [Source.Gate.length _ e.curve,exp_add,exp_add,exp_log hw,exp_log h₁]
    rfl
  have hb : lengthLog P.t P.s P.center P.u y = P.t + log (U P.s P.center P.u) + log (q 0) := by
    apply exp_injective
    rw [Source.Gate.length _ e.curve,exp_add,exp_add,exp_log hu,exp_log h₂]
    unfold q
    rw [location_zero (P := P)]
  rw [log_mul hd.ne' h₂.ne',dilation,log_div hu.ne' hw.ne'] at hf
  rw [ha,hb]
  convert hf using 2
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile
end
