module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Readout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle.Spectrum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Spectrum

/-! Identify the low transfer at the actual table by the physical
radial modes. All factors have a common lower bound at the cutoff. -/


@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle

open Critical Network Network.Flow Network.Flow.Slot Filter
open scoped Topology Ring

open Stress.Insertion.Radial (UnitRadius)
open Stress.Multiple.Expansion (modes)

open Network.Eliminate (low)
open Network.Flow.Joint.Change (exterior exterior_analytic)

variable {Q : FieldLaw 2} {Δ p d u : ℝ} [FiniteDimensional ℝ (low Q Δ p)]
    {κ : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} (X : Supply κ Q Δ p d u η)


set_option maxHeartbeats 900000
set_option maxRecDepth 4096

theorem low_spectrum (s : Flow.Spectrum Q Δ) :
    ∃ l : List ℝ, (∀ c ∈ l, (X.F.ratio.val⁻¹)^p ≤ c) ∧ remove (step X X.base) l = 0 := by
  let θ := X.F.ratio.val⁻¹
  have ht : UnitRadius θ :=
    ⟨inv_pos.mpr (one_pos.trans X.large),inv_le_one_of_one_le₀ X.large.le⟩
  let b := modes s.system.geometry.conformal s.system.geometry.bounded (s.system.finite p)
  rw [step_base]
  refine remove_spectrum (lowMap X.m) b.basis.toBasis (fun i => θ^(b.degree i)) _ ?_ ?_
  · intro i
    have hv : X.m.t (X.m.i (b.basis i)) = θ^(b.degree i) • X.m.i (b.basis i) := by
      rw [X.dilation,X.inclusion]
      exact b.law i _ ht
    change X.m.π (X.m.t (X.m.i (b.basis i))) = θ^(b.degree i) • b.basis i
    rw [hv,map_smul,X.m.retract]
  · exact fun i => Real.rpow_le_rpow_of_exponent_ge ht.1 ht.2 (b.range i).2


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.High.Circle
end
