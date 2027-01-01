module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Schedule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Tip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Shrink

/-! A prescribed finite family of compact probes at the lowest real pixels evaluates the chosen transported word exactly. -/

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

open Joining.Experiment (Sample)
open Experiment.Reading (tip shrink reciprocalWidth)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable [Nonempty A] {Y : Reader (Word A m)} {H : Word A m → Law A}
    {P : Decoder Index A} {Δ : ℝ} {k N : ℕ} {Z : Finset Site}
    {q : Sequence (normalizedLaw Q) Y} {z : Site}

theorem continuous_shrink (Δ : ℝ) (m : ℕ) : Continuous (shrink Δ m) :=
  (continuous_const_smul _).comp ((Dilation.pull (reciprocalWidth m)).precomp ℝ).continuous

theorem pulls_shrink (Δ : ℝ) (m : ℕ) : Pulls (shrink Δ m) := by
  intro f
  refine ⟨((width m:ℝ)^3 / (width m:ℝ)^Δ)⁻¹ • (Dilation.pull (reciprocalWidth m) f),fun ω => ?_⟩
  rw [map_smul]
  rfl

def Assigned (a : Sample A m) (z : Site) (P : Decoder Index A) (Δ : ℝ)
    (g : Index → SpinTest 2) (F : SpinConfiguration 2 → Field 2) : Prop :=
  z ∈ a.layout.leaf ∧ ∀ σ d p e h,
    a.readers.law (⟨tip m a.depth (child m z d) p,h⟩,e) σ =
      bottom Δ m P (values g (shrink Δ m (F σ))) (a.depth+2)
        (child m (tip m a.depth (child m z d) p) e)

theorem Assigned.exact {a : Sample A m} {F : SpinConfiguration 2 → Field 2}
    (d : Cell (normalizedLaw Q) Y V)
    (h : Assigned a z P Δ d.image F)
    (hq : ∀ j, q.p j = bundle Δ m ((channel Δ H)^[j] P)) (σ : SpinConfiguration 2) :
    (a.readout H).read σ z = q.read d (a.depth+1) (shrink Δ m (F σ)) := by
  rw [Sequence.read,hq,← word Δ H P _ _ z]
  exact a.prescribed H h.1 σ _ (h.2 σ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
