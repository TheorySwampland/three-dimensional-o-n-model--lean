module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo.Integrable
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Linear
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Profile
public import UniqueCFT.Selection.Loop.Envelope
import UniqueCFT.Selection.PotentialPair
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith

/-! The positive radius work is bounded uniformly over the sampled
angles by a linear function of logarithmic time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo

open MeasureTheory Filter Real Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open StatisticalMechanics
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

open UniqueCFT.Selection.Loop
open Potential.Power (probability support)

theorem work_positive (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    0 ≤ mix p (fun b => work (entropy ν) b t) x := by
  let _ := probability hp
  apply integral_nonneg_of_ae
  filter_upwards [support p] with z hz
  have hb := time_aperture hx hz
  exact UniqueCFT.Selection.WingMotion.payment_nonneg (Plane.strip hν)
    (exp_pos t) (exp t) hb.1 (by linarith only [hb.2,pi_gt_three])

theorem work_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) :
    Weighted α (fun u => mix p (fun b => work (entropy ν) b u) x) t := by
  let _ := probability hp
  have hm : Measurable (fun u => mix p (fun b => work (entropy ν) b u) x) := by
    have hm : Measurable (fun q : ℝ × ℝ => (exp x*q.2,q.1)) :=
      (measurable_snd.const_mul _).prodMk measurable_fst
    exact ((measurable_work hν).comp hm).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨C,hC,hc⟩ := linear hν
  apply Weighted.all (t := 0) _ ha hm
  refine weighted_between ha hm (weighted_linear ha C C) (weighted_linear ha C C) ?_ ?_
  · intro u
    exact le_trans (neg_nonpos.mpr (by positivity)) (work_positive hν hp hx u)
  intro u
  rw [show C+C*|u| = C*(1+|u|) by rw [mul_add,mul_one]]
  have he := integral_mono_ae (work_integrable hν hp hx u)
    (integrable_const (μ := Potential.Power.law p) (C*(1+|u|))) (by
      filter_upwards [support p] with z hz
      exact (le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans
        (hc u _ (time_aperture hx hz))))
  rw [integral_const,probReal_univ,one_smul] at he
  exact he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Solo
end
