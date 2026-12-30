module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Plane
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Carry a test by the inverse of the full chart. The corresponding
length law includes the chart scale at each insertion and the
special denominator at the second. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion

open Filter MeasureTheory Real Set
open QFTInfra.Foundation (Point radius)
open Equator.Quiet.Sphere
open scoped Topology

def mapped (t s : ℝ) (x : Point 2) (u : ℝ) (z : Point 2) :=
  chartScale t s x • path (atPoint s x) z u

def multiplier (t s : ℝ) (x : Point 2) (u : ℝ) (z : Point 2) :=
  chartScale t s x / denominator (atPoint s x) z u

def pushed (t s : ℝ) (x : Point 2) (u : ℝ) (v : Point 2 → ℝ) (w : Point 2) :=
  v (path (atPoint s x) ((chartScale t s x)⁻¹ • w) (-u))

def carried (P : LengthPair) (t s : ℝ) (x : Point 2) (u : ℝ) (v : Point 2 → ℝ) (w : Point 2) :=
  deriv (fun r : ℝ => P (lengthLog t s x u + r • pushed t s x u v) 0 w) 0

variable {s u d : ℝ} {x z : Point 2}

theorem log_intensity (hd : d ≠ 0) (hs : 0 < s) :
    -(log (s ^ (-(d / 2))) / d) = log (√s) := by
  rw [Real.log_rpow hs, Real.log_sqrt hs.le]
  field_simp

theorem mapped_zero (t s : ℝ) (x : Point 2) (u : ℝ) : mapped t s x u 0 = 0 := by
  rw [mapped, path_origin, smul_zero]

theorem multiplier_zero (t s : ℝ) (x : Point 2) (u : ℝ) :
    multiplier t s x u 0 = chartScale t s x := by
  simp [multiplier, denominator, quadratic, radius]

theorem multiplier_pos (t : ℝ) (hs : 0 < s) (h : 0 < denominator (atPoint s x) z u) :
    0 < multiplier t s x u z :=
  div_pos (chartScale_pos t hs x) h

theorem denom_of_multiplier {t : ℝ} (h : 0 < multiplier t s x u z) :
    0 < denominator (atPoint s x) z u := by
  refine lt_of_le_of_ne (denominator_nonneg _ _ _) fun he => ?_
  rw [multiplier, ← he, div_zero] at h
  exact (lt_irrefl _ h)

theorem pushed_at (t : ℝ) (hs : 0 < s) (h : 0 < denominator (atPoint s x) z u)
    (v : Point 2 → ℝ) : pushed t s x u v (mapped t s x u z) = v z := by
  rw [pushed, mapped, inv_smul_smul₀ (chartScale_pos t hs x).ne', path_reverse h]

theorem mapped_length (t : ℝ) (hs : 0 < s) (h : 0 < denominator (atPoint s x) z u) :
    lengthLog t s x u (mapped t s x u z) =
      base z + log (√s) + log (multiplier t s x u z) := by
  apply Real.exp_injective
  have hp := add_pos_of_pos_of_nonneg one_pos (quadratic_nonneg z)
  have hr := Real.sqrt_pos.mpr hs
  rw [mapped, exp_scaled_length t hs, movingLength_path h, exp_add, exp_add, base, exp_log hp,
    exp_log hr, exp_log (multiplier_pos t hs h), multiplier, chartScale]
  field_simp

theorem carried_eq {P : LengthPair} {t : ℝ} {v : Point 2 → ℝ}
    (hd : d ≠ 0) (hs : 0 < s) (hv : SmoothTest v)
    (hc : Carries P (mapped t s x u) (multiplier t s x u))
    (hz : z ≠ 0) (h : 0 < denominator (atPoint s x) z u) :
    carried P t s x u v (mapped t s x u z) =
      ((chartScale t s x ^ 6)⁻¹ * denominator (atPoint s x) z u ^ 3) *
        Cap.slope (unitField P d) d (s ^ (-(d / 2))) z v := by
  have ht := chartScale_pos t hs x
  have hm : 0 < multiplier t s x u 0 := by rw [multiplier_zero]; exact ht
  rw [carried, Cap.slope, ← deriv_const_mul_field]
  refine congrArg (fun f : ℝ → ℝ => deriv f 0) (funext fun r => ?_)
  have he (q : Point 2) (hq : 0 < multiplier t s x u q) :
      (lengthLog t s x u + r • pushed t s x u v) (mapped t s x u q) =
        base q + log (√s) + r * v q + log (multiplier t s x u q) := by
    have hp := denom_of_multiplier hq
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, pushed_at t hs hp, mapped_length t hs hp]
    ring
  have hy := hc _ _ (round_direction v hv r (log (√s))) he 0 z hz.symm hm
    (multiplier_pos t hs h)
  rw [mapped_zero, multiplier_zero, multiplier] at hy
  rw [profile_eq P hd (Real.rpow_pos_of_pos hs _), hy]
  simp only [sub_eq_add_neg, log_intensity hd hs]
  field_simp


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Motion
end
