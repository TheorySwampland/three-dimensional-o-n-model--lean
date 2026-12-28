module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Rate

/-! The magnetic ratio with a strict power gain is multiplicative.
Its reciprocal grows at most linearly, uniformly over integer radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open NonGaussian (betaChi)
open NonGaussian.Threshold (axial axial_pos axial_antitone)
open NonGaussian.Qualification (amplitude amplitude_pos)
open Equator.Window.Ramp.Budget.Plan.Scale
open Thermal.Dose.Transport (magnet magnet_pos)

variable {ν : State} {l r R : ℕ} {α C : ℝ}

def gain (α : ℝ) (l R : ℕ) := ((l:ℝ)/R)^α

def price (ν : State) (α : ℝ) (l R : ℕ) := leg ν R / leg ν l * gain α l R

theorem gain_pos (α : ℝ) (hl : 1 ≤ l) (hr : 1 ≤ r) : 0 < gain α l r :=
  Real.rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr hl) (Nat.cast_pos.mpr hr)) _

theorem gain_mono (hα : 0 < α) (l : ℕ) (hr : 1 ≤ r) (hR : r ≤ R) :
    gain α l R ≤ gain α l r :=
  Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left
    (Nat.cast_nonneg l) (Nat.cast_pos.mpr hr) (Nat.cast_le.mpr hR)) hα.le

theorem gain_mul (α : ℝ) (l : ℕ) (hr : 1 ≤ r) (R : ℕ) :
    gain α l r * gain α r R = gain α l R := by
  have hp : 0 < (r:ℝ) := Nat.cast_pos.mpr hr
  rw [gain,gain,gain,← Real.mul_rpow (by positivity) (by positivity),
    div_mul_div_cancel₀ hp.ne']

theorem price_pos (hν : IsFreeBoundaryState betaChi ν) (α : ℝ)
    (hl : 1 ≤ l) (hr : 1 ≤ r) : 0 < price ν α l r :=
  mul_pos (div_pos (leg_pos hν _) (leg_pos hν _)) (gain_pos α hl hr)

theorem price_mul (hν : IsFreeBoundaryState betaChi ν) (α : ℝ)
    (l : ℕ) (hr : 1 ≤ r) (R : ℕ) :
    price ν α l r * price ν α r R = price ν α l R := by
  rw [price,price,price,mul_mul_mul_comm,gain_mul α l hr,
    mul_comm (leg ν r / leg ν l), div_mul_div_cancel₀ (leg_pos hν r).ne']

theorem leg_le_magnet (a : Growth ν α C) (hl : 1 ≤ l) :
    leg ν l ≤ Real.sqrt C * magnet ν l := by
  rw [leg,magnet,← Real.sqrt_mul a.constant_pos.le]
  exact Real.sqrt_le_sqrt (a.density _ hl).1

theorem magnet_le_leg (a : Growth ν α C) (hl : 1 ≤ l) :
    magnet ν l ≤ Real.sqrt C * leg ν l := by
  rw [leg,magnet,← Real.sqrt_mul a.constant_pos.le]
  exact Real.sqrt_le_sqrt (a.density _ hl).2

theorem relative_le (a : Growth ν α C) (hl : 1 ≤ l) (hR : l ≤ R) :
    relative ν R / relative ν l ≤ C * gain α l R := by
  have hp := relative_pos a.free
  have he := a.gain l R hl hR
  rw [← mul_div_assoc,le_div_iff₀ (hp R)] at he
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr' : 0 < (R:ℝ) := Nat.cast_pos.mpr (hl.trans hR)
  rw [gain,show (l:ℝ)/R = ((R:ℝ)/l)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity), ← div_eq_mul_inv,
    div_le_div_iff₀ (hp _) (by positivity), mul_comm]
  exact he

theorem charge_le (a : Growth ν α C) (hl : 1 ≤ l) (hR : l ≤ R) :
    amplitude ν R / amplitude ν l ≤ C * (leg ν R / leg ν l) * price ν α l R := by
  have h := relative_le a hl hR
  rw [relative_ratio, div_le_iff₀ (div_pos (axial_pos a.free _) (axial_pos a.free _))] at h
  refine h.trans_eq ?_
  rw [price,← leg_sq a.free R,← leg_sq a.free l,← div_pow]
  ring

theorem price_lower (a : Growth ν α C) (hl : 1 ≤ l) (hr : l ≤ r) :
    1 ≤ C * ((r:ℝ)/l) * price ν α l r := by
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hr' : 0 < (r:ℝ) := Nat.cast_pos.mpr (hl.trans hr)
  have ht := (one_le_div hl').mpr (Nat.cast_le.mpr hr)
  have hC := a.constant_pos
  have hv := a.gain l r hl hr
  rw [relative_ratio, ← mul_div_assoc,
    le_div_iff₀ (div_pos (axial_pos a.free l) (axial_pos a.free r))] at hv
  have hp := a.harmonic l r hl hr
  have h : (leg ν l / leg ν r * ((r:ℝ)/l)^α)^2 ≤ (C * ((r:ℝ)/l))^2 := by
    rw [mul_pow,div_pow,leg_sq a.free,leg_sq a.free,mul_pow]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left hv (by positivity :
      0 ≤ ((r:ℝ)/l)^α)).trans ?_)
    · ring
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp hC.le)
      (by positivity : 0 ≤ ((r:ℝ)/l)^α)).trans ?_
    rw [show ((r:ℝ)/l)^α * (C * (C * ((r:ℝ)/l)^(3/2-α))) =
      C^2 * (((r:ℝ)/l)^α * ((r:ℝ)/l)^(3/2-α)) by ring,
      ← Real.rpow_add (by positivity)]
    exact mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le ht (by push_cast; linarith)) (sq_nonneg C)
  have he := le_of_sq_le_sq h (by positivity)
  have hx := leg_pos a.free l
  have hy := leg_pos a.free r
  rw [price,gain,show (l:ℝ)/r = ((r:ℝ)/l)⁻¹ by rw [inv_div],Real.inv_rpow (by positivity)]
  field_simp at he ⊢
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
