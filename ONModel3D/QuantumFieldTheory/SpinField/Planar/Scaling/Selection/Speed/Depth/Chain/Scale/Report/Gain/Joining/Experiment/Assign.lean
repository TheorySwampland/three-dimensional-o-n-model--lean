module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Attached
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Rotate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Lowest

/-! The same address relation identifies a complete word at the priced cut.
No second law is used for the later comparison on finer letters. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open UniqueCFT.Report (Law)
open Critical MeasureTheory Filter Reference
open Recovery.Smooth.Exterior
open Recovery.Letter (Word Sensor)
open Recovery.Layer.Band.Tree (child)
open Recovery.Strong.Mesh (field)
open Translation.Placement
open Planar.Recovery (location)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m k L s N : ℕ} {Z : Finset Site}
    {Δ : ℝ} {p : Decoder Index A} {J : Finset Index}
    {S : LatticeFamily} {b : Spacing → Spacing}

namespace Pixels


variable {g : Lenses Z N}

namespace Placed

variable (h : Placed m k L s g J) (hS : IsRawField S) (hp : Uses p J)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Translation (Tilt)
variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {T : Tilt (Word A m)}
    {τ δ D : ℝ} {n : ℕ} {f : Lenses T.zone N} {z : Site}
    (d : Placed m k L s f J) (hν : IsFreeBoundaryState betaChi ν)
    (P : Sensor A 0 (Chain.radius m L s)) (σ₀ : SpinConfiguration 2)
    (hh : T.Disk δ D) (ht : |τ| < δ)
local notation "q₀" => (patch d hS hp (axialUnit hν) Δ)
local notation "a₀" => (Pixels.trial (Patch.graft q₀ P σ₀) σ₀ hh ht N n k)

omit [MeasurableSingletonClass A] in
theorem assigned (H : Word A m → Law A) (hz : z ∈ T.zone) (hn : z ∉ box N) :
    Translation.Placement.Assigned a₀ z p Δ (f z hz hn) (Translation.Placement.sample hν S m L (s+(k+1))) := by
  refine ⟨Finset.mem_union_left _ hz,?_⟩
  intro σ u r v hv
  have hx := d.agrees (n := n) (Δ := Δ) hS hp hν P σ₀ hh ht H hz hn σ
    (Exchange.spot z u r v) (Exchange.spot_root z u r v)
  unfold Exchange.spot at hx
  rw [Sample.lowest_child,dite_eq_left hv] at hx
  exact hx

end Placed
end Pixels

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
