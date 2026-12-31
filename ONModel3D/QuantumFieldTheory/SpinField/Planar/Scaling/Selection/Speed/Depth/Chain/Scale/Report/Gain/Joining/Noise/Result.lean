module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Cell.Recovery
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component

/-! Both real coordinates are reconstructed on one conditional
sample. The union of their stencils stays inside the support
of the original vector test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise

open Critical MeasureTheory Filter Reference
open UniqueCFT.Report (Law)
open Letter.Packet.Sensor (D)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Topology

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {h : ℝ} {n : ℕ}

open StatisticalMechanics
open StatisticalMechanics.PhaseDiagram.Pressure (box_card)
open Recovery.Letter
open scoped Classical

variable {W : Reader (A × Tag.Bits)} {j : Fin 2} {f ψ : RealTest} {S : Finset Site}
    {w : Site → ℝ} {m : ℕ} {C K c p : ℝ}

open QFTInfra.Foundation (Point)
variable [MeasurableSpace (A × Tag.Bits)] [MeasurableSingletonClass (A × Tag.Bits)]

theorem restores (hc : Stress.ConformalLaw μ h) (hprobe : Probes μ h ψ)
    (he : h < p) (hp : p ≤ 1) (hr : Spherical.Cell.Residue μ ψ W p) :
    Division.Restores μ (fun n => fine h n W) := by
  obtain ⟨c,hc',C,hC,ha⟩ := hr
  intro f hf
  have hi (i : Fin 2) : Reading μ (fun n => fine h n W)
      (componentTest (N := 2) i (projectTest (N := 2) i f)) (tsupport ⇑f) := by
    obtain ⟨hx,hX,ht⟩ := ha i
    exact scalar hc hprobe he hp hC hc' hx hX ht (fun _ => rfl)
      (hasCompactSupport_projectTest hf _) (tsupport_projectTest_subset _ _)
  have hh := (hi 0).add (hi 1)
  have hk := sum_component_project f
  change (∑ i : Fin 2, componentTest (N := 2) i (projectTest (N := 2) i f)) = f at hk
  rw [Fin.sum_univ_two] at hk
  rw [hk] at hh
  exact hh.restore

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Noise
