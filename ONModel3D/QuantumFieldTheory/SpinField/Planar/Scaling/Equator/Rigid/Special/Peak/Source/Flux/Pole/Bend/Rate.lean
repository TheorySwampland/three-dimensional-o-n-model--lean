module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Weight
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Cone.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Filter.Axis.Derivative
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Transport the derivative of conjugate heat to an arbitrary
plane. The two adjacent grades acquire different scale factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole

open Filter Set
open Equator.Peak.Wall.Width (output)
open Thermal.Dose.Transport.Physical (Heats unitRadial)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Flow Motion)
open WallFilter (Levels layer)
open WallFilter.Ray (lower raise bend)
open WallFilter.Cone (Rate dual fall)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {J : Conjugation H} {l : Flow (Motion H)} {p : ℝ → H →L[ℂ] H}
    {x y : H} {R e : ℝ} (hh : Heats J l p) (hs : Levels (unitRadial J l p))
local notation "Q" => unitRadial J l p
local notation "P" => WallFilter.Ray.plane J l p
local notation "F" => fall J l p
local notation "U" => WallFilter.Cone.rise J l p
local notation "E" => WallFilter.Cone.energy J p
local notation "D" => WallFilter.Cone.drive J l p
local notation "W" => bend J l p 1

open WallFilter.Ray (push_dilate plane_apply heat_layer lower_mem raise_mem)
open WallFilter.Cone (dual_rate energy_apply fall_apply rise_apply)
include hh

omit [CompleteSpace H] in
theorem plane_dual {t : ℝ} (hR : 0 < R) (ht : 0 < t) (x : H) :
    P R (dual J p ((2*R)*t) x) = dual J p t (P R x) := by
  rw [plane_apply,plane_apply,dual,dual,output,output,push_dilate hh _ ht.le,
    Real.exp_log (by positivity),hh.push_add zero_le_one (by positivity),
    hh.push_add (by positivity) zero_le_one,add_comm 1]

omit [CompleteSpace H] in
theorem plane_rate (hR : 0 < R) (h : Rate (dual J p) x y) :
    Rate (dual J p) (P R x) (P R ((2*R) • y)) := by
  have h₃ := h.rescale (by positivity : 0 < 2*R)
  unfold Rate at *
  refine (((P R).continuous.tendsto _).comp h₃).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [Function.comp_apply,ContinuousLinearMap.map_smul_of_tower,map_sub,plane_dual hh hR ht]

omit [CompleteSpace H] in
theorem dual_derivative (h : Rate (dual J p) x y) :
    HasDerivWithinAt (fun t => J.push (p t) x) y (Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_tendsto_slope,show Ici (0:ℝ) \ {0} = Ioi 0 by ext; simp [lt_iff_le_and_ne,ne_comm]]
  have hz : J.push (p 0) x = x := by rw [J.push_apply,hh.zero,J.twice]
  simpa only [slope_fun_def,sub_zero,vsub_eq_sub,hz,Rate,dual] using h

omit [CompleteSpace H] in
theorem plane_double (hR : 0 < R) (hx : x ∈ layer Q e) :
    p R (P R x) = (2:ℝ)^(-e) • P (2*R) x := by
  have h := heat_layer hh hx hR hR.le
  rw [← two_mul,Real.mul_rpow (by norm_num) hR.le,ContinuousLinearMap.map_smul_of_tower,
    mul_comm _ (R^(-e)),mul_smul] at h
  exact (smul_right_injective _ (Real.rpow_pos_of_pos hR _).ne') h

def tangent (J : Conjugation H) (l : Flow (Motion H)) (p : ℝ → H →L[ℂ] H) (x : H) :=
  fall J l p x + (4:ℝ) • (WallFilter.Cone.rise J l p x - WallFilter.Cone.energy J p x)

include hs in
theorem plane_derivative (hR : 0 < R) (hx : x ∈ layer Q e) :
    HasDerivWithinAt (fun t => J.push (p t) (p R (P R x)))
      (p R (R • P R (tangent J l p x))) (Ici 0) 0 := by
  have h := dual_derivative hh (plane_rate hh (by positivity : 0 < 2*R) (dual_rate hh hs hx))
  rw [plane_double hh hR hx]
  have ht := h.const_smul ((2:ℝ)^(-e))
  simp only [ContinuousLinearMap.map_smul_of_tower]
  refine ht.congr_deriv ?_
  simp only [tangent,energy_apply hh hs hx,rise_apply hh hs hx,fall_apply hh hs hx,
    map_add,map_sub,ContinuousLinearMap.map_smul_of_tower,plane_double hh hR (lower_mem e x),
    plane_double hh hR (raise_mem e x),plane_double hh hR hx]
  rw [show -(e-1) = -e+1 by ring,show -(e+1) = -e-1 by ring,
    Real.rpow_add (by norm_num),Real.rpow_sub (by norm_num),Real.rpow_one]
  module

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux.Pole
end
