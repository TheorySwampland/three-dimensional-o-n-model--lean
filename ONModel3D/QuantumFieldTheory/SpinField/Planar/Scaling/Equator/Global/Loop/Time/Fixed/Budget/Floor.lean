module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Pi.Bounds

/-! Compare the complete signed driver with the free slope at the
outer aperture. The full angle ordering is used before taking time means. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed

open MeasureTheory Real Filter Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open scoped Topology

open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

open UniqueCFT.Selection.WingMotion (freeSlope)
open Potential.Power (law support probability)

theorem order (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) :
    AntitoneOn (fun β => freeSlope (entropy ν) β t) (Ioc (0:ℝ) (1/16)) := by
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have hi := Radial.unit_force (Plane.box hν) (Plane.strip hν) (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) hc hw
  exact Radial.ordered (Plane.strip hν) (Plane.reflection hν) hi (by norm_num) t

theorem pair_pos (hν : IsFreeBoundaryState betaChi ν) (t : ℝ) :
    0 ≤ pairLog (entropy ν) t := by
  obtain ⟨_,_,h⟩ := Bound.pair hν
  exact (h t).1

theorem error_pos (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ Solo.error (entropy ν) (exp x) t :=
  Sweep.Shoulder.soloError_nonneg (Plane.strip hν) (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) (exp_pos t) (exp_pos x) (by linarith only [hx,pi_gt_three])

theorem reserve_pos (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ reserve (entropy ν) x t := add_nonneg (pair_pos hν _) (error_pos hν hx _)

theorem slope_floor (hν : IsFreeBoundaryState betaChi ν) (hx : exp x ≤ 1/16) (t : ℝ) :
    -(4*reserve (entropy ν) x t) ≤ freeSlope (entropy ν) (exp x) t := by
  have hn := Solo.Profile.nonneg (Plane.strip hν) (f := Solo.retain (exp x)) (by
    intro θ _
    unfold Solo.retain
    split <;> norm_num) t
  rw [Solo.Reserve.retained _ (exp_pos x)] at hn
  have hh := mul_le_of_le_one_left (pair_pos hν t) (by linarith only [hx] : exp x ≤ 1)
  unfold reserve Solo.error
  exact le_trans (by linarith only [hn,hh,pair_pos hν t])
    (Solo.lower hν ⟨exp_pos x,hx⟩ t)

theorem driver_eq (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    driver (entropy ν) p x t =
      π * mix p (fun b => freeSlope (entropy ν) b t) x + 2*π*motion (entropy ν) p x t := by
  have hf := Solo.Reserve.slope_integrable hν hp hx t
  have hw := Solo.work_integrable hν hp hx t
  unfold driver motion mix flux
  rw [integral_add (hf.const_mul π) (hw.const_mul (2*π)),integral_const_mul,integral_const_mul]

theorem endpoint_le (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    freeSlope (entropy ν) (exp x) t ≤
      mix p (fun b => freeSlope (entropy ν) b t) x := by
  let _ := probability hp
  have hh := integral_mono_ae (integrable_const (freeSlope (entropy ν) (exp x) t))
    (Solo.Reserve.slope_integrable hν hp hx t)
    ((support p).mono fun z hz => order hν t (time_aperture hx hz)
      ⟨exp_pos _,hx⟩ (mul_le_of_le_one_right (exp_pos x).le hz.2))
  simpa only [integral_const,probReal_univ,one_smul,mix] using hh

theorem driver_abs (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    |driver (entropy ν) p x t| ≤ driver (entropy ν) p x t + 8*π*reserve (entropy ν) x t := by
  have hd := mul_le_mul_of_nonneg_left
    ((slope_floor hν hx t).trans (endpoint_le hν hp hx t)) pi_pos.le
  have hw : 0 ≤ motion (entropy ν) p x t := Solo.work_positive hν hp hx t
  have hh := mul_nonneg pi_pos.le hw
  have hr := mul_nonneg pi_pos.le (reserve_pos hν hx t)
  rw [driver_eq hν hp hx]
  exact abs_le.mpr ⟨by linarith only [hd,hh],by linarith only [hr]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
