module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Force
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Plane
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Prior.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Panel

/-! Linear bounds on the measured plane at equal radii. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time

open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)
open NonGaussian (betaChi)
open Plane (entropy)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}

theorem log_estimate (hν : IsFreeBoundaryState betaChi ν) :
    ∃ b K U : ℝ, LogEstimate (entropy ν) b K U :=
  Bound.estimate_of hν (Bound.round hν)

theorem disk_linear (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |diskLog (entropy ν) t| ≤ C*(1+|t|) :=
  Bound.disk_of hν (Bound.round hν)

theorem linear (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      |Radial.mean (entropy ν) β t t| + |work (entropy ν) β t| ≤ C*(1+|t|) := by
  have hs := Plane.strip hν
  have he := Probe.Straight.Side.exterior hν
  obtain ⟨_,_,hc,_,hw⟩ := Prior.rectangle
  have h := Plane.box hν
  obtain ⟨_,hk,hh⟩ := Radial.half_bound h hs he hc hw
  have hp := Radial.panels h hs.site hc hw
  have hg := Radial.balance h hs he hc hw
  obtain ⟨D,hD,hd⟩ := Bound.force_linear hs he hk hh hp hg
  obtain ⟨C,hC,hc'⟩ := disk_linear hν
  exact Bound.mean hs (force_data hν).2.1 hC hD hc' hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time
end
