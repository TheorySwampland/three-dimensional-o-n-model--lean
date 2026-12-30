module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Undisplaced.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Active
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Arrival.Window
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Identity

/-! Positivity, decay and the resampling identity in one row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row

open Critical NonGaussian MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (axial boxDensity)
open Thermal.Length.Return (Active)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem active (hν : Row β ν) : Active ν := by
  rw [hν.state]
  exact Active.of_mem ⟨hν.pos,hν.le⟩

theorem stationary (hν : Row β ν) : IsTranslationInvariant ν := by
  rw [hν.state]
  exact XY.freeState_stationary hν.pos.le

theorem axial_pos (hν : Row β ν) (r : ℕ) : 0 < axial ν r := hν.active.axial_pos r

theorem amplitude_pos (hν : Row β ν) (r : ℕ) : 0 < Qualification.amplitude ν r :=
  hν.active.amplitude_pos r

theorem twoPoint_le_density (hν : Row β ν) {v M : ℕ} {x : Site}
    (hv : 0 < v) (hM : 0 < M) (hx : (v : ℝ) ≤ M * ‖x‖) :
    twoPoint ν x ≤ pointDecayConstant * (M : ℝ)^3 * boxDensity ν v := by
  obtain ⟨i,hi⟩ := QFTInfra.LatticeMaximalCorrelation.exists_dist_eq_coord x 0
  rw [dist_zero_right,Pi.zero_apply,Int.cast_zero,sub_zero,← Int.cast_abs,
    Int.abs_eq_natAbs,Int.cast_natCast] at hi
  rw [hi] at hx
  have h : v ≤ M * (x i).natAbs := by exact_mod_cast hx
  let r := min v (x i).natAbs
  have hr : v ≤ M * r := by
    unfold r
    rcases le_total v (x i).natAbs with hle | hle
    · rw [min_eq_left hle]
      exact Nat.le_mul_of_pos_left _ hM
    · rwa [min_eq_right hle]
  have hp : 0 < r := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he,mul_zero] at hr
    exact hv.not_ge hr
  refine (hν.twoPoint_le_axial x i).trans ((hν.axial_antitone (min_le_right v _)).trans ?_)
  have hc := pointDecayConstant_pos
  have hb := hν.boxSum_pos v
  have hp' : 0 < (r:ℝ) := Nat.cast_pos.mpr hp
  have hv' : 0 < (v:ℝ) := Nat.cast_pos.mpr hv
  have hmul : (v:ℝ) ≤ M * (r:ℝ) := by exact_mod_cast hr
  refine (hν.axial_upper hp).trans ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hν.boxSum_mono (min_le_left _ _)) hc.le) (by positivity)).trans ?_)
  rw [Threshold.boxDensity,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv'.le hmul 3)
    (mul_nonneg hc.le hb.le)
  rw [mul_pow] at hh
  exact hh.trans_eq (by ring)

theorem response_le_twoPoint (hν : Row β ν) {Λ : Finset Site} {q : ↥Λ → ℝ} (hq : q ≤ 1)
    (a b : ↥Λ) :
    Bridge.response (Bridge.freeGraph hν.pos.le Λ) q a b ≤ twoPoint ν (b.val-a.val) := by
  have h := Length.Arrival.response_le hν.pos.le hq a b
  rwa [← hν.state] at h

theorem exterior_pair (hν : Row β ν) (A : Finset Site)
    (F G : C(SpinConfiguration 2,ℝ)) (hG : ∀ σ η, G (fillRegion A σ η) = G σ) :
    (∫ σ, F σ * G σ ∂ν.toMeasure) = ∫ σ, resample β A F σ * G σ ∂ν.toMeasure := by
  simpa only [ContinuousMap.mul_apply, ExternalField.resample_mul_exterior β A F G hG]
    using Stiffness.Window.integral_resample hν.gibbs A (F*G)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Row
