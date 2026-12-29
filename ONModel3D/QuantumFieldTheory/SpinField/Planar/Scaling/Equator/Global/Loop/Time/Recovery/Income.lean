module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Allowance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Recovery.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The time derivative contributes the difference of the two
endpoint values of the same angular primitive. Apply the quiet
bounds before comparing any unsigned reading with this difference. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery

open Filter MeasureTheory Set Real StatisticalMechanics
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.Loop
open NonGaussian (betaChi)
open Plane (entropy)
open Window (aperture lossRate table)

variable {S : Finset Sweep.Site → ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {α p z C D γ q : ℝ} {T t : ℕ → ℝ} {k : ℕ → ℕ}

variable {x a b u H K : ℝ} {j : ℕ}

open Solo (signal cap)


theorem Calm.toll (h : Calm (entropy ν) α p z γ t) (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j => Drift.reading (entropy ν) α p j (aperture z j)) :=
  ⟨.of_forall fun j => (Drift.reading_continuous hν h.alpha h.power.1
    (h.aperture_small j) j).intervalIntegrable,h.cost⟩

theorem Calm.flux (h : Calm (entropy ν) α p z γ t) (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j => smooth α (driver (entropy ν) p (aperture z j))) := by
  constructor
  · exact .of_forall fun j => (continuous_smooth h.alpha (driver_measurable hν h.power.1 _)
      (driver_weighted hν h.alpha h.power.1 (h.aperture_small j))).intervalIntegrable
  obtain ⟨q,C,hC,hq⟩ := h.level
  intro a b _
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [hq (max |a| |b|)] with j hj
  have hx := h.aperture_small j
  have hi := smooth_increment h.alpha
    (profile_measurable (Plane.strip hν) h.power.1 _) (driver_measurable hν h.power.1 _)
    (profile_weighted hν h.alpha h.power.1 hx) (driver_weighted hν h.alpha h.power.1 hx)
    (driver_increment hν h.power.1 hx)
  filter_upwards [hj] with i hu
  rw [intervalIntegral.integral_comp_add_left,← hi]
  change table (potential (entropy ν) α p) z j (t i+b) -
    table (potential (entropy ν) α p) z j (t i+a) ≤ _
  linarith only [(abs_le.mp (hu a (le_max_left ..))).1,(abs_le.mp (hu b (le_max_right ..))).2]

theorem Calm.allowance (h : Calm (entropy ν) α p z γ t) (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 ≤ K) (hH : 0 ≤ H) :
    Cost t γ (Recovery.allowance (entropy ν) α p z γ K H) := by
  have hh := (((h.flux hν).add (Cost.rate t γ hK)).add
    ((h.toll hν).scale hH)).scale (inv_pos.mpr pi_pos).le
  rw [show Recovery.allowance (entropy ν) α p z γ K H =
      (fun j s => π⁻¹ * (smooth α (driver (entropy ν) p (aperture z j)) s + K * exp (-γ*j) +
        H * Drift.reading (entropy ν) α p j (aperture z j) s)) by
    funext j s
    rw [Recovery.allowance,div_eq_inv_mul]]
  exact hh

theorem Calm.difference (h : Calm (entropy ν) α p z γ t)
    (hν : IsFreeBoundaryState betaChi ν) :
    Cost t γ (fun j s => |smooth α (Probe.Straight.arm (entropy ν) (Drift.span j)) s -
      smooth α (pairLog (entropy ν)) s|) := by
  refine ((h.toll hν).scale (by positivity : 0 ≤ 4 / π)).mono
    (.of_forall fun j => ?_) (.of_forall fun j s => ?_)
  · have hh := continuous_smooth h.alpha
      (Probe.Straight.Edge.measurable_arm (Plane.strip hν) (Drift.span_mem j).1)
      (Prefix.secant hν h.alpha (Drift.span_mem j).1 0)
    have hi := continuous_smooth h.alpha
      (Probe.Straight.reading_continuous (Plane.strip hν)).measurable (Solo.strip_weighted hν h.alpha 0)
    exact (hh.sub hi).abs.intervalIntegrable
  rw [Drift.reading,div_mul_eq_mul_div,le_div_iff₀ pi_pos]
  have hn := Solo.cap_nonneg hν h.alpha p (aperture z j) s
  have hw := smooth_nonneg h.alpha
    (Solo.work_positive hν h.power.1 (h.aperture_small j)) s
  linarith only [mul_nonneg h.power.1.le hn,mul_nonneg pi_pos.le hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Recovery
