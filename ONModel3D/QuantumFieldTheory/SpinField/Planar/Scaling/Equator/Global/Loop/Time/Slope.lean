module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Sector
import UniqueCFT.Selection.Loop.Envelope
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Angular derivative and linear time envelopes for a fixed opening. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Filter MeasureTheory Real Set
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open scoped Topology
open StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Potential.Power (law support probability)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x α : ℝ}

theorem profile_order (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ angleRate (entropy ν) p (t,x) := by
  let _ := probability hp
  obtain ⟨C,_,hc⟩ := linear hν
  have hi := mix_integrable hp (mean_slice (Plane.strip hν) t)
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t u hu)) hx
  have hs := Radial.sector (Plane.strip hν) (force_data hν).2.1
  apply mul_nonneg hp.le
  apply sub_nonneg.mpr
  have h := integral_mono_ae hi (integrable_const (Radial.mean (entropy ν) (exp x) t t))
    ((support p).mono fun z hz => hs.order t t (time_aperture hx hz) ⟨exp_pos _,hx⟩
      (mul_le_of_le_one_right (exp_pos _).le hz.2))
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

theorem profile_derivative (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x < 1/16) (t : ℝ) :
    HasDerivAt (fun z => profile (entropy ν) p (t,z)) (angleRate (entropy ν) p (t,x)) x := by
  obtain ⟨C,_,hc⟩ := linear hν
  exact mix_hasDerivAt hp (mean_slice (Plane.strip hν) t)
    (fun u hu => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t u hu)) hx
    (radial_mean_continuous (Plane.strip hν) (force_data hν).2.1 ⟨exp_pos _,hx⟩ t t)

theorem profile_bounds (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t x : ℝ, exp x ≤ 1/16 →
      |profile (entropy ν) p (t,x)| ≤ C + C * |t| ∧
      ‖angleRate (entropy ν) p (t,x)‖ ≤ (2*p)*(C + C * |t|) := by
  let _ := probability hp
  obtain ⟨C,hC,hc⟩ := linear hν
  refine ⟨C,hC,?_⟩
  intro t x hx
  have hu (b : ℝ) (hb : b ∈ Ioc 0 (1/16 : ℝ)) :
      |Radial.mean (entropy ν) b t t| ≤ C + C * |t| := by
    rw [show C + C * |t| = C * (1+|t|) by rw [mul_add,mul_one]]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t b hb)
  have ht : |profile (entropy ν) p (t,x)| ≤ C + C * |t| := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le (integrable_const (C + C * |t|) (μ := law p)) ?_).trans ?_
    · filter_upwards [support p] with z hz
      rw [Real.norm_eq_abs]
      exact hu _ (time_aperture hx hz)
    · simp
  refine ⟨ht, ?_⟩
  simp only [angleRate, Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  rw [mul_comm 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((abs_sub _ _).trans ((add_le_add (hu _ ⟨exp_pos _,hx⟩) ht).trans_eq (two_mul _).symm)) hp.le

theorem profile_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x ≤ 1/16) : Weighted α (fun u => profile (entropy ν) p (u,x)) 0 := by
  obtain ⟨C,_,hc⟩ := profile_bounds hν hp
  exact weighted_between ha (profile_measurable (Plane.strip hν) hp x)
    (weighted_linear ha C C) (weighted_linear ha C C)
    (fun u => (abs_le.mp (hc u x hx).1).1) (fun u => (abs_le.mp (hc u x hx).1).2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
