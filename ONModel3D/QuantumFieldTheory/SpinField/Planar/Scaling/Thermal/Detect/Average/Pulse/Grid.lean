module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Pulse.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Pulse.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Precision
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Scale.Resolution
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Relay.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A uniform error allowance for each reporting window on the stopped grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse

open Scaling.Equator Scaling.Equator.Window Scaling.Equator.Window.Ramp
open Scaling.Equator.Window.Ramp.Budget Scaling.Equator.Window.Ramp.Budget.Plan Scaling.Equator.Window.Ramp.Budget.Plan.Pulse

variable {β : ℝ}

open MeasureTheory Finset StatisticalMechanics

open Budget.Trial

open Scale (step sigma)

variable {ν : Channel.State} {R : ℕ} {N : ℝ}

theorem error_tag (t : Grid β ν R N) (U : Finset Site)
    (ω : t.Ω U) (b : ↥(t.B U)) {i : ℕ} (hi : i < t.f)
    (k : ℕ) (hk : 8 ≤ t.σ * (k+1:ℝ)) :
    24 * error ν (t.tag U ω b i) k ≤ allowance t.C k / N^4 := by
  let o := Geometry.location t.r ω b
  let q := Scale.omega t.α (Scale.step t.J) N
  have ha := t.resolution.growth
  have hl : 1 ≤ t.length i := t.resolution.inner.trans (t.radii hi).1
  have hT : t.length i ≤ Scale.radius t.r N 1 :=
    (t.radii hi).2.1.le.trans (t.resolution.level t.stop hi).wall
  have hs := Trial.Relay.trial_square (o := o) ha hl hT (Trial.Relay.PairBound.full ha.free _) q
  have hc := ha.constant_pos
  have hm := even ha.free _ _ (by positivity : 0 ≤ 4096 * t.C * q^2) hs (k+1)
  have hw : (q^2)^(k+1) ≤ 1/N^4 := omega_power t.resolution.large.le k hk
  refine (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 24)).trans ?_
  rw [mul_pow (4096 * t.C), Nat.cast_add,Nat.cast_one]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left hw
    (allowance_nonneg hc.le k)).trans_eq (by ring : allowance t.C k * (1/N^4) = _))
  unfold allowance
  exact le_of_eq (by ring)

theorem trial (t : Grid β ν R N) (U : Finset Site)
    (ω : t.Ω U) (b : ↥(t.B U)) {i : ℕ} (hi : i < t.f) :
    24 * error ν (t.tag U ω b i) (order t.σ) ≤ allowance t.C (order t.σ) / N^4 :=
  error_tag t U ω b hi _ (order_le t.resolution.reserve)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Window.Ramp.Budget.Plan.Pulse
end
