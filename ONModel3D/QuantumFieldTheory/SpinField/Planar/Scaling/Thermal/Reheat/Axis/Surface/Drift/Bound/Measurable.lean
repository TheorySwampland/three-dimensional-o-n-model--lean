module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Measurable
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Measurable
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Integral
import UniqueCFT.Entropy.Loop.ForceWork
import UniqueCFT.Selection.PotentialFillet

/-! Joint measurability of the thermal flux in opening and time. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Equator Equator.Loop Equator.Loop.Time
open MeasureTheory Real StatisticalMechanics Set
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Sweep.Shoulder
open UniqueCFT.Selection.WingMotion (tangentFactor freeSlope)

theorem measurable_slope (_hI : Input) (τ : Length.Band) :
    Measurable (fun q : ℝ × ℝ => freeSlope (Surface.entropy τ) q.1 q.2) := by
  have hs := Surface.strip τ
  have hw : Measurable tangentFactor := by
    change Measurable (fun β : ℝ => 2 * tan (β/2) / β)
    simp only [tan_eq_sin_div_cos]
    fun_prop
  have hp : Measurable (pairLog (Surface.entropy τ)) := (Equator.Loop.Probe.Straight.reading_continuous hs).measurable
  have ht : Measurable (straightLog (Surface.entropy τ)) := (Equator.Loop.Probe.Straight.ceiling_continuous hs).measurable
  exact ((hw.comp measurable_fst).mul ((ht.sub hp).comp measurable_snd)).sub
    ((measurable_deficit hs).div measurable_fst)

theorem measurable_work (_hI : Input) (τ : Length.Band) :
    Measurable (fun q : ℝ × ℝ => work (Surface.entropy τ) q.1 q.2) :=
  measurable_payment _ (measurable_exp.comp measurable_snd)
    (measurable_exp.comp measurable_snd) measurable_fst

theorem measurable_flux (hI : Input) (τ : Length.Band) :
    Measurable (fun q : ℝ × ℝ => flux (Surface.entropy τ) q.1 q.2) :=
  ((measurable_slope hI τ).const_mul π).add ((measurable_work hI τ).const_mul (2*π))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
