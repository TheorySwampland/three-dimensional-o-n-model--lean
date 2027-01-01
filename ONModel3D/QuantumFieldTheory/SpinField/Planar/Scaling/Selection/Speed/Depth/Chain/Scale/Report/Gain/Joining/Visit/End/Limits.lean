module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Transfer.Ring
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Thick.Aperture
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Update.Ring.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Space
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Decay.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Spatial.Reported
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Exterior.Wide
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Display

/-! Shared small tolerances for the two annuli, sheet localization, spatial decay and the exterior barrier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical NonGaussian Filter
open Radial.Magnetic.Word.TreeJet
open Radial.Magnetic.Actual
open Radial.Magnetic.Actual.Ancestor
open Report.Gain.Carrier.Balance (display)
open scoped Topology

variable {ν : Collision.State}

structure Limits (hν : IsFreeBoundaryState betaChi ν) (ε η : ℝ) : Prop where
  letter : 0 < ε
  sample : 0 < η
  aperture : ε ≤ (Thick.aperture hν).choose
  ring : ε ≤ (Transfer.ring hν).choose
  physical : η ≤ (Update.Ring.physical hν).choose
  sheet : η ≤ (display hν).choose
  space : η ≤ (Decay.space hν).choose
  actual : η ≤ (Decay.actual hν).choose
  spatial : η ≤ (Spatial.supported hν).choose
  exterior : η ≤ (Exterior.wide hν).choose

theorem limits (hν : IsFreeBoundaryState betaChi ν) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), Limits hν ε η := by
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Thick.aperture hν).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Transfer.ring hν).choose_spec.1)] with ε he ha hr
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Update.Ring.physical hν).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (display hν).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Decay.space hν).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Decay.actual hν).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Spatial.supported hν).choose_spec.1),
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (Exterior.wide hν).choose_spec.1)]
    with η hη hp hs hd hx hy hw
  exact ⟨he,hη,ha,hr,hp,hs,hd,hx,hy,hw⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
