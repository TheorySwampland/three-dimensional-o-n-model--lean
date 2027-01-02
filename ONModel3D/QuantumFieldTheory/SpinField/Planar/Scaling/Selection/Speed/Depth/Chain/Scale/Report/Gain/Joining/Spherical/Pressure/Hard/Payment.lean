module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Valid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard.Test
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Each reciprocal magnetic unit pays the conformal power and the
spherical volume charge. Both fit inside an exponent of five quarters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard

open Network Network.Flow
open Atlas (Cell embed embed_norm origin)
open QFTInfra.Foundation (Point Config radius)
open Spherical.Projection.Registration (Model)
open Mixed (Graph)
open Critical (Spacing)
open Network.Volume (unitVolume unitVolume_pos)
open scoped Classical

variable {κ : Type} {F : Frame κ} {n : ℕ} {r : ℝ}
    (M : Model F) (c : Fin n → Fin 2) (x : Config 2 n) (a : Fin n → Spacing)

open Mixed.Magnetic (sphere)
open Mixed.Magnetic.Raw (globalAt)
open Atlas (unit_pos)
open Finset

variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {b : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l b η C A Δ)
    {g : Graph} {z : Atlas.Space}

set_option maxHeartbeats 740000
set_option synthInstance.maxHeartbeats 140000

variable {ε δ : ℝ} {f : SpinTest 2}

open Real (exp)

omit [Fintype κ] in
theorem factor_one : 1 ≤ factor M := by
  have := M.guard_pos
  unfold factor
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (by norm_num) this) F.period_gt.le

theorem conversion_le (z : Point 2) (q : Spacing) (hd : 0 ≤ δ) :
    conversion δ q z ≤ (q.val⁻¹)^δ := by
  refine Real.rpow_le_rpow (div_nonneg (Atlas.unit_pos _).le q.property.le) ?_ hd
  rw [div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_pos.mpr q.property).le (Atlas.unit_le _)

omit [Fintype κ] in
theorem pay (hr : 0 < r) (hu : r ≤ 1) (hd : 0 ≤ δ) (he : δ ≤ 1)
    (hs : shift M ≤ 1/4) (t : ℝ) (ht : 0 < t) (hl : t ≤ 1) (z : Point 2) :
    (r/(tick M (r*t)).val)^shift M * conversion δ (tick M (r*t)) z ≤
      (factor M/r)^((5:ℝ)/4) * t^(-((5:ℝ)/4)) := by
  let q := tick M (r*t)
  have hq := q.property
  have hv := factor_pos M
  have hh : 1 ≤ q.val⁻¹ :=
    one_le_inv₀ hq |>.mpr ((tick_le M (mul_pos hr ht)).trans
      ((mul_le_of_le_one_right hr.le hl).trans hu))
  have hr' : r/q.val ≤ q.val⁻¹ := by
    rw [div_eq_mul_inv]
    exact mul_le_of_le_one_left (by positivity) hu
  refine (mul_le_mul (Real.rpow_le_rpow (div_nonneg hr.le hq.le) hr' (shift_pos M).le)
    (conversion_le z q hd) (conversion_pos _ _ _).le (by positivity)).trans ?_
  rw [← Real.rpow_add (inv_pos.mpr hq)]
  refine (Real.rpow_le_rpow_of_exponent_le hh (by linarith only [hs,he] :
    shift M+δ ≤ 5/4)).trans ?_
  rw [Real.rpow_neg ht.le,← div_eq_mul_inv,← Real.div_rpow (by positivity) ht.le]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  have ht' : r*t ≤ factor M*q.val := factor_bound M (mul_pos hr ht)
  rw [le_div_iff₀ ht, le_div_iff₀ hr, mul_assoc, inv_mul_le_iff₀ hq, mul_comm t, mul_comm q.val]
  exact ht'

def tax (r : ℝ) := M.cost * exp M.loss * (factor M/r)^((5:ℝ)/4)

omit [Fintype κ] in
theorem tax_pos (hr : 0 < r) : 0 < tax M r :=
  mul_pos (mul_pos M.cost_pos (Real.exp_pos _))
    (Real.rpow_pos_of_pos (div_pos (factor_pos M) hr) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Hard
end
