module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Drift.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Solo
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Late
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Retained.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three readings appearing in the signed transport estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift

open Filter Real Set
open scoped Topology
open MeasureTheory StatisticalMechanics
open UniqueCFT.Selection UniqueCFT.Selection.Loop
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open NonGaussian (betaChi)
open Plane (entropy)
open Solo (signal q mask cap)

/-- All three observations use the same time and opening. -/
def reading (S : Finset Sweep.Site → ℝ) (α p : ℝ) (k : ℕ) (x t : ℝ) :=
  π/4 * |smooth α (Probe.Straight.arm S (span k)) t - smooth α (pairLog S) t| +
  π * smooth α (fun u => mix p (fun b => work S b u) x) t +
  p * smooth α (signal S (cap p (exp x))) t

/-- Retain the same reading even at interior points of the band. -/
def Adjusted (S : Finset Sweep.Site → ℝ) (α p z : ℝ) (T e : ℕ → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ t ≥ T k, ∀ x ≤ Window.aperture z k,
    reading S α p k x t - e k ≤
      smooth α (driver S p x) t - 1/128 * smooth α (fun u => angleRate S p (u,x)) t

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {p x α : ℝ}

theorem arm_positive (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α) (k : ℕ) (t : ℝ) :
    0 ≤ smooth α (Probe.Straight.arm (entropy ν) (span k)) t :=
  smooth_nonneg ha (fun u => (Probe.Straight.Edge.arm_bounds (Plane.strip hν)
    (span_mem k).1 u).1) t

theorem reading_nonneg (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (k : ℕ) (t : ℝ) :
    0 ≤ reading (entropy ν) α p k x t := by
  have hw := smooth_nonneg ha (Solo.work_positive hν hp hx) t
  have hc := Solo.cap_nonneg hν ha p x t
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) (abs_nonneg _))
    (mul_nonneg pi_pos.le hw)) (mul_nonneg hp.le hc)

theorem reading_continuous (hν : IsFreeBoundaryState betaChi ν) (ha : 0 < α)
    (hp : 0 < p) (hx : exp x ≤ 1/16) (k : ℕ) :
    Continuous (reading (entropy ν) α p k x) := by
  have hs := Plane.strip hν
  have hF := continuous_smooth ha (Probe.Straight.Edge.measurable_arm hs (span_mem k).1)
    (Prefix.secant hν ha (span_mem k).1 0)
  have hX := continuous_smooth ha (Probe.Straight.reading_continuous hs).measurable
    (Solo.strip_weighted hν ha 0)
  have hW : Measurable (fun u => mix p (fun b => work (entropy ν) b u) x) := by
    let _ := Potential.Power.probability hp
    have hm : Measurable (fun v : ℝ × ℝ => (exp x*v.2,v.1)) :=
      (measurable_snd.const_mul _).prodMk measurable_fst
    exact ((measurable_work hν).comp hm).stronglyMeasurable.integral_prod_right'.measurable
  have hZ : Measurable (signal (entropy ν) (cap p (exp x))) :=
    Solo.Profile.measurable hs (f := fun _ => cap p (exp x))
      (Solo.cap_measurable measurable_const measurable_const measurable_snd) measurable_id
  exact (((hF.sub hX).abs.const_mul _).add
    ((continuous_smooth ha hW (Solo.work_weighted hν ha hp hx 0)).const_mul _)).add
      ((continuous_smooth ha hZ (Solo.cap_weighted hν ha p x 0)).const_mul _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Drift
end
