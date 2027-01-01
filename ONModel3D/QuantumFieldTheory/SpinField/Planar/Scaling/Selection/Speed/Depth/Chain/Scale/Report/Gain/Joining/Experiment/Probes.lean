module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Coarsen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Recover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Checked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Placement.Pixel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry

/-! The initial finite and stationary magnetic readers furnish all the stopping tests, using the same initial decoder at every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Equator.Rigid (axialUnit normalizedLaw)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Smooth.Exterior.Ball (values)
open Translation.Placement
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase)
open Selection.Letter.Packet.Sensor (Approaches step)
open Selection.Letter.Packet.Field.Radial (System)
open Selection.Letter.Packet.Field.Symmetry (Covariant)
open scoped Classical Topology

namespace Reading

variable {A : Type} [Fintype A] {Q : FieldLaw 2} {m : ℕ}
    {Δ : ℝ} {c : Spacing} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {V W : Reader A}

structure Probes (Q : FieldLaw 2) (c : Spacing) (Δ : ℝ)
    (β : Group3 →* Equiv.Perm A) (K : Channel (width m) A) (V W : Reader A) where
  initial : Decoder Index A
  fixed : Fixed initial
  start : ∀ ω, initial.law (values tests ω) = (rebase Q c V).law ω
  turn : Covariant β V
  final : Decoder Index A
  last : ∀ ω, final.law (values tests ω) = W.law ω
  coarse : Sequence (normalizedLaw Q) (groupedReader W Δ m)
  fine : FineFamily (normalizedLaw Q) final Δ m
  rule : Meet.Mixing.Interior K
  word : ∀ l, coarse.p l = bundle Δ m ((channel Δ (Meet.Terminal.rule rule 0))^[l] initial)
  pixel : ∀ h y l, (fine h y).p l =
    view Δ m (h+2) y ((channel Δ (Meet.Terminal.rule rule 0))^[l] initial)

theorem probes (sy : System Q Δ) (hi : Meet.Mixing.Interior K)
    (ht : Meet.Restart.Tight W) (hv : Covariant β V)
    (hw : ∃ U, W = rebase Q c U ∧
      Approaches (Q.map fun ω => c.val • ω) (fun k => (step Δ K)^[k] V) U)
    {a : Decoder Index A} (hf : Fixed a)
    (ha : ∀ ω, a.law (values tests ω) = (rebase Q c V).law ω) :
    Nonempty (Probes Q c Δ β K V W) := by
  obtain ⟨U,rfl,h⟩ := hw
  obtain ⟨u,hu⟩ := exists_decoder ht
  exact ⟨⟨a,hf,ha,hv,u,hu,
    word_sequence sy hi h ha hf (V := groupedReader (rebase Q c U) Δ m) (fun _ _ => rfl),
    fun j => fine_sequence sy h hi ha hf hu (j+2),hi,fun _ => rfl,fun _ _ _ => rfl⟩⟩

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
