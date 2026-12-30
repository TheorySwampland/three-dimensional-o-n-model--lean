module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Measurable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Flux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Slope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Driver
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Driver
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Sector
import UniqueCFT.Selection.Loop.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Mean and angle profiles of a thermal row yield the clock increments of its averaged driver. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Equator Equator.Loop Equator.Loop.Time
open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Potential.Power (law support probability)

variable {p x α : ℝ}

theorem profile_order (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ angleRate (Surface.entropy τ) p (t,x) := by
  let _ := probability hp
  obtain ⟨C,_,hc⟩ := linear hI τ
  have hi := mix_integrable hp (mean_slice (Surface.strip τ) t)
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t u hu)) hx
  have hs := Radial.sector (Surface.strip τ) (force_data hI τ).2.1
  apply mul_nonneg hp.le
  apply sub_nonneg.mpr
  have h := integral_mono_ae hi (integrable_const (Radial.mean (Surface.entropy τ) (exp x) t t))
    ((Potential.Power.support p).mono fun z hz => hs.order t t (time_aperture hx hz) ⟨exp_pos _,hx⟩
      (mul_le_of_le_one_right (exp_pos _).le hz.2))
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem profile_derivative (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x < 1/16) (t : ℝ) :
    HasDerivAt (fun z => Equator.Loop.Time.profile (Surface.entropy τ) p (t,z)) (angleRate (Surface.entropy τ) p (t,x)) x := by
  obtain ⟨C,_,hc⟩ := linear hI τ
  exact mix_hasDerivAt hp (mean_slice (Surface.strip τ) t)
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t u hu)) hx
    (radial_mean_continuous (Surface.strip τ) (force_data hI τ).2.1 ⟨exp_pos _,hx⟩ t t)

theorem profile_bounds (hI : Input) (τ : Length.Band) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ, exp x ≤ 1/16 →
      |Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)| ≤ C + C * |t| ∧
      ‖angleRate (Surface.entropy τ) p (t,x)‖ ≤ (2*p)*(C + C * |t|) := by
  let _ := probability hp
  obtain ⟨C,hC,hc⟩ := linear hI τ
  refine ⟨C,hC,?_⟩
  intro t x hx
  have hu (b : ℝ) (hb : b ∈ Ioc 0 (1/16 : ℝ)) :
      |Radial.mean (Surface.entropy τ) b t t| ≤ C + C * |t| := by
    rw [show C + C * |t| = C * (1+|t|) by rw [mul_add,mul_one]]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t b hb)
  have ht : |Equator.Loop.Time.profile (Surface.entropy τ) p (t,x)| ≤ C + C * |t| := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (C + C * |t|) (μ := Potential.Power.law p)) ?_).trans ?_
    · filter_upwards [Potential.Power.support p] with z hz
      rw [Real.norm_eq_abs]
      exact hu _ (time_aperture hx hz)
    · simp
  refine ⟨ht, ?_⟩
  simp only [angleRate, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans ((add_le_add (hu _ ⟨exp_pos _,hx⟩) ht).trans_eq (two_mul _).symm)) hp.le

theorem profile_weighted (hI : Input) (τ : Length.Band) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x ≤ 1/16) : Weighted α (fun u => Equator.Loop.Time.profile (Surface.entropy τ) p (u,x)) 0 := by
  obtain ⟨C,_,hc⟩ := profile_bounds hI τ hp
  exact weighted_between ha (profile_measurable (Surface.strip τ) hp x)
    (weighted_linear ha C C) (weighted_linear ha C C)
    (fun u => (abs_le.mp (hc u x hx).1).1) (fun u => (abs_le.mp (hc u x hx).1).2)

private theorem flux_slice (hI : Input) (τ : Length.Band) (x : ℝ) :
    Measurable (Function.uncurry (fun z => flux (Surface.entropy τ) (exp x * z))) :=
  measurable_slice (flux (Surface.entropy τ)) (measurable_flux hI τ) x

private theorem flux_rows (hI : Input) (τ : Length.Band) (p : ℝ)
    (hx : exp x ≤ 1/16) :
    ∃ C : ℝ, ∀ᵐ z ∂Potential.Power.law p, ∀ t : ℝ,
      IntervalIntegrable (flux (Surface.entropy τ) (exp x * z)) volume t (t+1) ∧
      (∫ v in t..t+1, |flux (Surface.entropy τ) (exp x * z) v|) ≤ C*(1+|t|) := by
  obtain ⟨C,_,hc⟩ := flux_window hI τ
  refine ⟨C,?_⟩
  filter_upwards [Potential.Power.support p] with z hz
  have hb := time_aperture hx hz
  exact fun t => ⟨flux_integrable hI τ hb t (t+1), hc t _ hb⟩

theorem driver_measurable (hI : Input) (τ : Length.Band) (hp : 0 < p) (x : ℝ) :
    Measurable (driver (Surface.entropy τ) p x) := by
  let _ := probability hp
  exact (flux_slice hI τ x).stronglyMeasurable.integral_prod_left.measurable

theorem driver_weighted (hI : Input) (τ : Length.Band) (hα : 0 < α) (hp : 0 < p)
    (hx : exp x ≤ 1/16) : Weighted α (driver (Surface.entropy τ) p x) 0 := by
  let _ := probability hp
  obtain ⟨_,h⟩ := flux_rows hI τ p hx
  exact mixed_weighted hα (flux_slice hI τ x) h

theorem driver_increment (hI : Input) (τ : Length.Band) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (a b : ℝ) :
    Equator.Loop.Time.profile (Surface.entropy τ) p (b,x) - Equator.Loop.Time.profile (Surface.entropy τ) p (a,x) =
      ∫ t in a..b, driver (Surface.entropy τ) p x t := by
  let _ := probability hp
  obtain ⟨_,h⟩ := flux_rows hI τ p hx
  obtain ⟨C,_,hc⟩ := linear hI τ
  have hi (t : ℝ) : Integrable (fun z => Radial.mean (Surface.entropy τ) (exp x * z) t t) (Potential.Power.law p) :=
    mix_integrable hp (mean_slice (Surface.strip τ) t) (C := C*(1+|t|))
      (fun y hy => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t y hy)) hx
  refine Eq.trans ?_ (mixed (flux_slice hI τ x) h a b).2.symm
  unfold Equator.Loop.Time.profile mix
  rw [← integral_sub (hi b) (hi a)]
  apply integral_congr_ae
  filter_upwards [Potential.Power.support p] with z hz
  exact plane hI τ (time_aperture hx hz) a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
