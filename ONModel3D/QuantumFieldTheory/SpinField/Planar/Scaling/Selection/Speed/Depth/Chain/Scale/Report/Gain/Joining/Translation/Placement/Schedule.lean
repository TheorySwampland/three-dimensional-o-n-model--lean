module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Joint.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Each prescribed finite restart depth can be included in the stopping conditions on the original magnetic visit axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement

open MeasureTheory Filter Reference
open Critical
open QFTInfra.Foundation (Point)
open UniqueCFT.Report (Law)
open Recovery.Smooth.Exterior
open Meet.Restart (Tight)
open scoped Classical Topology


variable {A I : Type} [Fintype A] {U : Reader A}
open Recovery.Smooth.Exterior.Ball (Compact read values measurable_values)

open Equator.Rigid (axialUnit normalizedLaw)
open NonGaussian
open Recovery.Strong.Mesh (field)
variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2} {c : Spacing} {m L : ℕ}
    {D : Field 2 → Field 2} {V : Set (Point 2)}

def sample (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (m L i : ℕ) :=
  field S (axialUnit hν) (Meet.Restart.mesh (Chain.radius m L i))

theorem visit_axis (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) [IsCountablyGenerated (Chain.axis ν S p Q m L)] :
    Tendsto (fun i => ν.map (sample hν S m L i)) (Chain.axis ν S p Q m L)
      (𝓝 (normalizedLaw Q)) := by
  refine tendsto_iff_seq_tendsto.mpr fun j hj => ?_
  have ht := (Chain.on_axis hν hS hp hQ hc hm L).comp hj
  rw [Chain.joint_eq hν hS hp hQ hc] at ht
  exact Carrier.Spin.Joint.normalized hν hS hp hQ ht

theorem schedule (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (hQ : Q ∈ clusterLaws ν S p) (hc : (Meet.Restart.joint hν S p Q c).NeBot)
    (hm : 0 < m) [IsCountablyGenerated (Chain.axis ν S p Q m L)]
    (h : Continuous D) (hd : MeasurePreserving D (normalizedLaw Q).toMeasure (normalizedLaw Q).toMeasure)
    (q : Sequence (normalizedLaw Q) U) [Fintype I] (d : I → Cell (normalizedLaw Q) U V)
    (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in Chain.axis ν S p Q m L, ∀ y,
      Checked ν.toMeasure (sample hν S m L i) D q (d y) k ε :=
  checked_many h hd (fun _ => (lattice_scaled hS (axialUnit hν) _).1)
    (visit_axis hν hS hp hQ hc hm) q d k he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
