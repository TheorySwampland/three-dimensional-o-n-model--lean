module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Retreat
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Under

/-! The descendants of a fixed upper site use exactly the remaining uncorrected channel steps on the selected chart coordinates. -/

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
open Experiment.Reading (shrink reciprocalWidth)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable [Nonempty A] {Y : Reader (Word A m)} {H : Word A m → Law A}
    {P : Decoder Index A} {Δ : ℝ} {k N : ℕ} {Z : Finset Site}
    {q : Sequence (normalizedLaw Q) Y} {z : Site}

variable {h : ℕ} {B : Type} [Fintype B] {R : Reader B} {u : Decoder Index A}
    {d : Cell (normalizedLaw Q) R V} {j : ℕ → ℕ} {a : ℕ → Sample A m}
open Recovery.Plane (Realization)
open Recovery.Separation.Transfer (Vanishes)

def Agrees (a : Sample A m) (H : Word A m → Law A) (w : Site)
    (P : Decoder Index A) (Δ : ℝ) (g : Index → SpinTest 2)
    (F : SpinConfiguration 2 → Field 2) : Prop :=
  ∀ σ i, ancestor m (a.depth+2) i = w →
    a.lowest H σ i = bottom Δ m P (values g (shrink Δ m (F σ))) (a.depth+2) i

theorem Agrees.fine {e : Sample A m} {F : SpinConfiguration 2 → Field 2}
    (hk : h+1 ≤ e.depth) (hd : Agrees e H (ancestor m (h+1) z) P Δ d.image F)
    (v : ↥(box m)) (σ : SpinConfiguration 2) :
    e.rawReader H (h+1) σ (child m z v) =
      ((channel Δ H)^[e.depth-h] P).law
        (tree Δ m (values d.image (shrink Δ m (F σ))) (h+2) (child m z v)) := by
  rw [e.raw_prescribed H hk σ _ v (hd σ),← pushed]
  rw [show h+2+(e.depth-h) = e.depth+2 by omega]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement
end
