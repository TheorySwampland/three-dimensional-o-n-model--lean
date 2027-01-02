module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Clipped
import Mathlib.Tactic.Positivity

/-! The inverse cubic density on a selected region is controlled by one area term and the gap of the combined old and auxiliary centers. The statement includes the empty family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Spherical Spherical.Projection
open Spherical.Mixed (Graph)
open Spherical.Atlas (Cell Space area)
open Spherical.Pressure.Convolution (inventory entry)
open MeasureTheory Metric
open scoped Classical ENNReal Topology

variable {g v : Graph} {d r : ℝ} {y z : Space}
set_option maxHeartbeats 900000

open Seed.Cap.Occupied.History (Cloud)
variable {a b : Cloud} {s : ℝ}

def inverseCube (a : Cloud) (d : ℝ) (y : Space) := ((clipped a d y)^3)⁻¹

theorem inverseCube_nonneg (hd : 0 < d) (a : Cloud) (y : Space) :
    0 ≤ inverseCube a d y := (inv_pos.mpr (pow_pos (clipped_pos hd a y) _)).le

theorem inverseCube_measurable (a : Cloud) (d : ℝ) :
    Measurable (inverseCube a d) := ((clipped_measurable a d).pow_const 3).inv

theorem clipped_integral (hd : 0 < d) (a : Cloud) (E : Set Space) :
    (∫⁻ y in E, ENNReal.ofReal (inverseCube a d y) ∂area) ≤
      ENNReal.ofReal ((d^3)⁻¹ * area.real E + 3*a.cost d) := by
  rw [ENNReal.ofReal_add (mul_nonneg (by positivity) measureReal_nonneg)
    (mul_nonneg zero_le_three (a.lower _)),ENNReal.ofReal_mul (by positivity),
    ofReal_measureReal (measure_ne_top area E)]
  by_cases he : Nonempty a.I
  · simp only [inverseCube,clipped,ite_eq_left he,
      fun y => Atlas.Gap.clipped (D := d) (Atlas.Gap.reach_pos a.pos a.point y)]
    rw [lintegral_add_left measurable_const,setLIntegral_const]
    exact add_le_add le_rfl ((lintegral_mono' Measure.restrict_le_self le_rfl).trans
      (Atlas.Gap.above_bound a.pos a.point d))
  simp only [inverseCube,clipped,ite_eq_right he,setLIntegral_const]
  exact le_add_of_nonneg_right zero_le

theorem inverseCube_integrable (hd : 0 < d) (a : Cloud) (E : Set Space) :
    IntegrableOn (inverseCube a d) E area := by
  refine ⟨(inverseCube_measurable a d).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall (inverseCube_nonneg hd a))]
  exact (clipped_integral hd a E).trans_lt ENNReal.ofReal_lt_top

theorem inverseCube_bound (hd : 0 < d) (a : Cloud) (E : Set Space) :
    (∫ y in E, inverseCube a d y ∂area) ≤ (d^3)⁻¹ * area.real E + 3*a.cost d := by
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg
    (mul_nonneg (by positivity) measureReal_nonneg)
    (mul_nonneg zero_le_three (a.lower d)))).mp
  rw [ofReal_integral_eq_lintegral_ofReal (inverseCube_integrable hd a E)
    (.of_forall (inverseCube_nonneg hd a))]
  exact clipped_integral hd a E

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
