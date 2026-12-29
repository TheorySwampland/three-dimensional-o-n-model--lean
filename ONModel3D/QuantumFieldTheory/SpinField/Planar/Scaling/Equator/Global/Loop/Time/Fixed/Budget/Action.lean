module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Fixed.Budget.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo

/-! Three positive terms retained from the time derivative, before
and after the common exponential average. -/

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

theorem retained_measurable (hν : IsFreeBoundaryState betaChi ν) (p : ℝ) :
    Measurable (retained (entropy ν) p) :=
  Solo.Profile.measurable (Plane.strip hν) (f := fun _ : ℝ => q p 1)
    (Solo.q_measurable measurable_const measurable_const measurable_snd) measurable_id'

theorem motion_measurable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (x : ℝ) :
    Measurable (motion (entropy ν) p x) := by
  let _ := Potential.Power.probability hp
  have hm : Measurable (fun q : ℝ × ℝ => (exp x*q.2,q.1)) :=
    (measurable_snd.const_mul _).prodMk measurable_fst
  exact ((measurable_work hν).comp hm).stronglyMeasurable.integral_prod_right'.measurable

theorem action_measurable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (x : ℝ) :
    Measurable (action (entropy ν) p x) :=
  ((retained_measurable hν p).add (motion_measurable hν hp x)).add
    (angle_measurable (Plane.strip hν) hp x)

theorem retained_nonneg (hν : IsFreeBoundaryState betaChi ν) (p t : ℝ) :
    0 ≤ retained (entropy ν) p t :=
  Solo.Profile.nonneg (Plane.strip hν) (f := q p 1)
    (fun _ h => le_min (rpow_nonneg (div_nonneg h.1.le zero_le_one) _) zero_le_one) t

theorem action_nonneg (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (t : ℝ) : 0 ≤ action (entropy ν) p x t :=
  add_nonneg (add_nonneg (retained_nonneg hν p t) (Solo.work_positive hν hp hx t))
    (profile_order hν hp hx t)

theorem retained_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (p t : ℝ) :
    Weighted α (retained (entropy ν) p) t := by
  simpa only [exp_zero,retained] using Solo.q_weighted hν ha p 0 t

theorem action_weighted (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    Weighted α (action (entropy ν) p x) t :=
  ((retained_weighted hν ha p t).add (Solo.work_weighted hν ha hp hx t)).add
    (Solo.angle_weighted hν ha hp hx t)

theorem action_eq (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (t : ℝ) :
    smooth α (action (entropy ν) p x) t =
      smooth α (retained (entropy ν) p) t + smooth α (motion (entropy ν) p x) t +
        smooth α (fun u => angleRate (entropy ν) p (u,x)) t := by
  have hz := retained_weighted hν ha p t
  have hw : Weighted α (motion (entropy ν) p x) t := Solo.work_weighted hν ha hp hx t
  exact (Solo.smooth_sum (hz.add hw) (Solo.angle_weighted hν ha hp hx t)).trans
    (congrArg (· + _) (Solo.smooth_sum hz hw))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Fixed
end
