module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Seminorm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Kernel

/-! Elementary comparisons in the free prediction seminorm, including
the lower estimate which identifies the coefficient of the central spin. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open Equator.Window.Ramp.Budget.Plan.Scale
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall.Prediction (Pin)
open Thermal.Exclusion.Wall.Response.Vector (mirror_spin)

variable {ν : State} {α C H B : ℝ} {l r R : ℕ} {X : Observable}

theorem gain_le_one (hα : 0 < α) (hl : 1 ≤ l) (hR : l ≤ R) :
    gain α l R ≤ 1 := by
  have hr : 0 < (R:ℝ) := Nat.cast_pos.mpr (hl.trans hR)
  exact Real.rpow_le_one (by positivity) ((div_le_one hr).mpr (Nat.cast_le.mpr hR)) hα.le

theorem leg_le (a : Growth ν α C) (hl : 1 ≤ l) (hR : l ≤ R) :
    leg ν l ≤ C * ((R:ℝ)/l) * leg ν R := by
  have he := price_lower a hl hR
  have hp := div_pos (leg_pos a.free R) (leg_pos a.free l)
  have hc := a.constant_pos
  rw [← one_le_div (leg_pos a.free l), mul_div_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hp.le (gain_le_one a.pos hl hR)) (by positivity))

theorem price_shift (a : Growth ν α C) (hl : 1 ≤ l) (hr : 1 ≤ r) (hR : r ≤ R) :
    price ν α l r ≤ C * ((R:ℝ)/r) * price ν α l R := by
  rw [← price_mul a.free α l hr R, mul_left_comm]
  exact le_mul_of_one_le_right (price_pos a.free α hl hr).le (price_lower a hr hR)

theorem prediction_compare (hH : 0 < H) (hp : Pin H) (hl : 1 ≤ l) (hR : l ≤ R)
    (hx : IsBoundedObservable X) (hs : DependsOn X (box l : Set Site)) :
    prediction X R ≤ H * prediction X l := by
  rw [prediction_wall hx.1 l]
  exact (prediction_le_update (hl.trans hR) hR hx).trans
    (WallGate.cube_comparison (hp _ hl) hH hl hR (hx.gibbsAverage _)
      ((wall_dependsOn hl hx.1 hs).mono (Finset.coe_subset.mpr Finset.sdiff_subset)))

theorem prediction_bounded (hr : 1 ≤ r) (hx : IsBoundedObservable X)
    (hb : ∀ σ, |X σ| ≤ B) : prediction X r ≤ B := by
  refine (prediction_le_integral hr hx.1 (hx.integrable _)).trans ?_
  simpa using integral_mono (hx.integrable (freeCube r)).abs (integrable_const B) hb

theorem spin_lower (a : Growth ν α C) (hH : 0 < H) (hp : Pin H) (hl : 1 ≤ l)
    (i : Fin 2) : leg ν l ≤ (40*C*H) * prediction (spin i) l := by
  have h₁ := Shell.mirror_le_prediction_bounded a.free hl hH (hp _ hl)
    (coordinate_bounded 0 i) ((spin_local l).support i) (by omega : 8*l < 10*l)
  rw [mirror_spin a.free] at h₁
  have h₂ : leg ν (20*l) ≤ 2 * Real.sqrt (Critical.Drop.axial ν (20*l) / 2) := by
    have hx := NonGaussian.Threshold.axial_pos a.free (20*l)
    change Real.sqrt (NonGaussian.Threshold.axial ν (20*l)) ≤
      2 * Real.sqrt (NonGaussian.Threshold.axial ν (20*l) / 2)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hx.le,Real.sq_sqrt (by positivity)]
    linarith
  have h₃ := leg_le a hl (by omega : l ≤ 20*l)
  rw [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr hl : 0 < (l:ℝ)).ne'] at h₃
  push_cast at h₃
  have hc := a.constant_pos
  refine h₃.trans ((mul_le_mul_of_nonneg_left
    (h₂.trans (mul_le_mul_of_nonneg_left h₁ zero_le_two)) (by positivity)).trans_eq ?_)
  unfold spin
  ring

theorem spin_upper (h : ∀ l : ℕ, 1 ≤ l → ∀ i σ, |center l i σ| ≤ B * leg ν l)
    (hl : 1 ≤ l) (i : Fin 2) : prediction (spin i) l ≤ B * leg ν l := by
  have hu : IsBoundedObservable (spin i) := coordinate_bounded 0 i
  rw [prediction_wall hu.1]
  simpa using integral_mono ((hu.gibbsAverage (box (l-1))).integrable
    (freeCube l)).abs (integrable_const (B * leg ν l)) (h l hl i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
