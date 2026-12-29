module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Profile
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Mixed.Weighted

/-! # Logarithmic time increments of the aperture average

The common flux bound on unit windows both controls the time kernel and
permits exchanging the signed time integral with the aperture law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open MeasureTheory Real Set StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Potential.Power (law support probability)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {α p x : ℝ}

private theorem measurable_slice (f : ℝ → ℝ → ℝ)
    (hf : Measurable (fun q : ℝ × ℝ => f q.1 q.2)) (x : ℝ) :
    Measurable (Function.uncurry (fun z => f (exp x * z))) :=
  hf.comp (show Measurable (fun q : ℝ × ℝ => (exp x * q.1,q.2)) by fun_prop)

private theorem flux_slice (hν : IsFreeBoundaryState betaChi ν) (x : ℝ) :
    Measurable (Function.uncurry (fun z => flux (entropy ν) (exp x * z))) :=
  measurable_slice (flux (entropy ν)) (measurable_flux hν) x

private theorem flux_rows (hν : IsFreeBoundaryState betaChi ν) (p : ℝ)
    (hx : exp x ≤ 1/16) :
    ∃ C : ℝ, ∀ᵐ z ∂law p, ∀ t : ℝ,
      IntervalIntegrable (flux (entropy ν) (exp x * z)) volume t (t+1) ∧
      (∫ v in t..t+1, |flux (entropy ν) (exp x * z) v|) ≤ C*(1+|t|) := by
  obtain ⟨C,_,hc⟩ := flux_window hν
  refine ⟨C,?_⟩
  filter_upwards [support p] with z hz
  have hb := time_aperture hx hz
  exact fun t => ⟨flux_integrable hν hb t (t+1), hc t _ hb⟩

theorem driver_measurable (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p) (x : ℝ) :
    Measurable (driver (entropy ν) p x) := by
  let _ := probability hp
  exact (flux_slice hν x).stronglyMeasurable.integral_prod_left.measurable

theorem driver_weighted (hν : IsFreeBoundaryState betaChi ν) (hα : 0 < α) (hp : 0 < p)
    (hx : exp x ≤ 1/16) : Weighted α (driver (entropy ν) p x) 0 := by
  let _ := probability hp
  obtain ⟨_,h⟩ := flux_rows hν p hx
  exact mixed_weighted hα (flux_slice hν x) h

theorem driver_increment (hν : IsFreeBoundaryState betaChi ν) (hp : 0 < p)
    (hx : exp x ≤ 1/16) (a b : ℝ) :
    profile (entropy ν) p (b,x) - profile (entropy ν) p (a,x) =
      ∫ t in a..b, driver (entropy ν) p x t := by
  let _ := probability hp
  obtain ⟨_,h⟩ := flux_rows hν p hx
  obtain ⟨C,_,hc⟩ := linear hν
  have hi (t : ℝ) : Integrable (fun z => Radial.mean (entropy ν) (exp x * z) t t) (law p) :=
    mix_integrable hp (mean_slice (Plane.strip hν) t) (C := C*(1+|t|))
      (fun y hy => (le_add_of_nonneg_right (abs_nonneg _)).trans (hc t y hy)) hx
  refine Eq.trans ?_ (mixed (flux_slice hν x) h a b).2.symm
  unfold profile mix
  rw [← integral_sub (hi b) (hi a)]
  apply integral_congr_ae
  filter_upwards [support p] with z hz
  exact plane hν (time_aperture hx hz) a b

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
