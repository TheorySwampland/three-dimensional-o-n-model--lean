module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Raw.Multiplier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Identify the reference profile and control the spatial regularity
of every neighboring length function at the same scale. -/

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

open Source.Gate (width width_pos origin)

def span (s : ℝ) := (width s * √s)⁻¹

theorem span_one (hs : 0 < s) : 1 ≤ span s := by
  have hr := sqrt_pos.mpr hs
  have hw := width_pos hs
  rw [span,one_le_inv₀ (mul_pos hw hr),← le_div_iff₀ hr,one_div]
  exact min_le_right ..

variable {P : Tile} (e : Patch P B)
include e

theorem length_eq (v y : Point 2) :
    lengthLog P.t P.s (P.source v) P.u y =
      P.t+log (U P.s (P.source v) P.u)+log (1+Source.quadratic (location P v y)) := by
  apply exp_injective
  rw [Source.Gate.length _ e.curve, exp_add,exp_add,exp_log (U_pos e.curve.le _ _),
    exp_log (positive _)]
  rfl

theorem reference (hs : B = Source.Gate.scale P.t P.s P.u P.center) (y : Point 2) :
    Final.Moment.level B (width P.s) (span P.s) P.originAt y =
      lengthLog P.t P.s P.center P.u y := by
  have hp := U_pos e.curve.le P.center P.u
  have hw := width_pos e.curve
  have hr := sqrt_pos.mpr e.curve
  have he : location P 0 y =
      (width P.s * √P.s) • (B⁻¹ • y-P.originAt) := by
    rw [location_zero (P := P),Tile.originAt,origin,Source.Gate.mark,Source.Gate.ratio,
      neg_smul,sub_neg_eq_add,smul_add,smul_smul,smul_smul,add_comm,hs,Source.Gate.scale]
    congr 2 <;> field_simp
  have ha : log B - log (width P.s) = P.t + log (U P.s P.center P.u) := by
    rw [hs,Source.Gate.scale,log_mul (mul_pos (exp_pos _) hw).ne' hp.ne',
      log_mul (exp_pos _).ne' hw.ne',log_exp]
    ring
  have hh := length_eq e 0 y
  rw [show P.source 0 = P.center by simp [Tile.source],he,quadratic_smul] at hh
  rw [hh,Final.Moment.level,ha,span,Source.quadratic]
  congr 3
  field_simp

theorem rate_bound (hv : ‖v‖ ≤ 1) (hs : B = Source.Gate.scale P.t P.s P.u P.center) :
    ratio P.t P.s P.u (P.source v) * B ≤ 2 := by
  have hr := Source.Gate.ratio_pos P.t e.curve P.u (P.source v)
  rw [hs]
  linarith only [mul_le_mul_of_nonneg_left (e.scale_le hv) hr.le,
    ratio_le P.t e.curve P.u (P.source v)]

theorem shape (hv : ‖v‖ ≤ 1) (hs : B = Source.Gate.scale P.t P.s P.u P.center) :
    Final.Moment.Shape B (width P.s) (span P.s) P.originAt
      (lengthLog P.t P.s (P.source v) P.u) := by
  refine ⟨fun y => by rw [reference e hs]; exact height e hv hs y,?_⟩
  intro y z hy
  rw [length_eq e,length_eq e,add_sub_add_left_eq_sub]
  have h₁ : ‖location P v y - location P v z‖ ≤ 2*(dist y z/B) := by
    rw [location,location,add_sub_add_left_eq_sub,← smul_sub,norm_smul,
      Real.norm_of_nonneg (Source.Gate.ratio_pos _ e.curve _ _).le,← dist_eq_norm,
      ← mul_div_assoc,le_div_iff₀ e.unit]
    linarith only [mul_le_mul_of_nonneg_right (rate_bound e hv hs)
      (dist_nonneg (x := y) (y := z))]
  have hp := div_nonneg (dist_nonneg (x := y) (y := z)) e.unit.le
  have hq := (div_le_one e.unit).mpr hy
  refine (radial (h₁.trans (mul_le_of_le_one_right zero_le_two hq))).trans ?_
  linarith only [h₁,hp,self_le_rpow_of_le_one hp hq (by norm_num : (1:ℝ)/8 ≤ 1)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Raw.Profile
end
