module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Variation.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Probe.Straight.Side.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Invariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Definition

/-! Specialize the radial identity to the entropy of the critical
free spin plane, using the same cube record as the prior rectangle
test. The realized slope and payment use all positive sampled angles. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation

open MeasureTheory Real StatisticalMechanics
open UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)
open Potential (opening)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : ℝ}

theorem plane (hν : IsFreeBoundaryState betaChi ν) (hr : Prior.Rectangle)
    (hz : exp z ≤ 1/16) :
    Potential.Variation (Radial.mean (entropy ν) ∘ opening z)
        (freeSlope (entropy ν) ∘ opening z)
        (fun j t u => Shoulder.payment (entropy ν) (exp t) (exp u) (opening z j)) ∧
      (∀ j t u, 0 ≤ Shoulder.payment (entropy ν) (exp t) (exp u) (opening z j)) ∧
      ∀ t, diskLog (entropy ν) t ≤ Radial.mean (entropy ν) (opening z 0) t t := by
  obtain ⟨_, _, hc, _, hw⟩ := hr
  exact physical (Plane.box hν) (Plane.strip hν) (Plane.reflection hν)
    (Probe.Straight.Side.exterior hν) hc hw (Potential.opening_valid hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Variation
