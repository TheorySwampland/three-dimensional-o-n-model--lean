module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Disk
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift.Bound.Round
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Linear
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Physical
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Radial.Panel

/-! Bound the thermal mean and work linearly in the logarithmic clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift

open Equator Equator.Loop Equator.Loop.Time
open Real Set MeasureTheory StatisticalMechanics
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open UniqueCFT.Selection.WingMotion (freeSlope)

private theorem round_at (hI : Input) (τ : Length.Band) :
    ∃ C d : ℝ, DiskExterior (Surface.entropy τ) C d := by
  obtain ⟨C,d,h⟩ := Drift.Bound.round hI
  exact ⟨C,d,h τ⟩

theorem log_estimate (hI : Input) (τ : Length.Band) :
    ∃ b K U : ℝ, LogEstimate (Surface.entropy τ) b K U :=
  Drift.Bound.estimate_of hI τ (round_at hI τ)

theorem disk_linear (hI : Input) (τ : Length.Band) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, |diskLog (Surface.entropy τ) t| ≤ C*(1+|t|) :=
  Drift.Bound.disk_of hI τ (round_at hI τ)

theorem linear (hI : Input) (τ : Length.Band) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t β : ℝ, β ∈ Ioc 0 (1/16:ℝ) →
      |Radial.mean (Surface.entropy τ) β t t| + |work (Surface.entropy τ) β t| ≤ C*(1+|t|) := by
  have hs := Surface.strip τ
  have he := Surface.Rim.exterior τ
  obtain ⟨_,_,hc,_,hw⟩ := hI.panel τ
  have h := Surface.partition τ
  obtain ⟨_,hk,hh⟩ := Radial.half_bound h hs he hc hw
  have hp := Radial.panels h hs.site hc hw
  have hg := Radial.balance h hs he hc hw
  obtain ⟨D,hD,hd⟩ := Equator.Loop.Time.Bound.force_linear hs he hk hh hp hg
  obtain ⟨C,hC,hc'⟩ := disk_linear hI τ
  exact Equator.Loop.Time.Bound.mean hs (force_data hI τ).2.1 hC hD hc' hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Drift
end
