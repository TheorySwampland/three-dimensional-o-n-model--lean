module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Probes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Model
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Symmetry

/-! The actual initial vector of magnetic tests supplies finite decoders for the stationary witness. The coarse and fine families use the same channel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference NonGaussian
open Recovery.Letter Recovery.Layer.Match
open Stress
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant Arranged)
open Selection.Letter.Packet.Field (Model)
open Meet.Restart (joint)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Equator.Rigid (normalizedLaw)
open scoped Classical Topology

namespace Reading

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r m n L : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d ξ θ τ δ η γ t : ℝ} {g : ↥(box n) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {h : Tag.Fits ν ε f R e d}
    {hψ : Stair.Interior ψ} {ρ : Group3 →* Equiv.Perm A}
    {D : (Tag.Slot (Piece.Row q r) ↥(box n) → ℝ) → Law (A × Tag.Bits)}
    {Q : FieldLaw 2} {p : RealTest} {Δ : ℝ} {c : Spacing}
    {v : Model Q Δ m (A × Tag.Bits)}

local notation "z₀" => (width m:ℝ)^Δ
local notation "P₀" => Lookup.masked hν hS h hψ (Chain.accepted ν g m z₀ t L) ξ g m z₀ D L
local notation "q₀" => Lookup.letters hν S h ψ ξ g m z₀ t D L

open Translation.Placement (vector vector_fixed vector_law)

theorem template (hψ : Stair.Interior ψ) (ha : Adapted f R ρ) (hi : Invariant ψ)
    (w : Lookup.Witness hν S p c h ψ ξ τ g t D ρ v) :
    Nonempty (Probes Q c Δ v.U.letter v.K (Meet.Restart.Tagged.reader h ψ ξ) v.W) := by
  have hc : Selection.Letter.Packet.Field.Symmetry.Covariant v.U.letter
      (Meet.Restart.Tagged.reader h ψ ξ) := by
    rw [w.action]
    exact Selection.Letter.Packet.Field.Symmetry.initial h ha hi ξ
  exact probes v.system v.interior (v.actual.inside.tight v.actual.narrow.le) hc w.approach
    (vector_fixed Q c (Tag.tests ψ f) (Tag.channel e R ξ)
      (Tag.channel_continuous e R ξ h.continuous) (Tag.tests_zero hψ h.zero))
    (fun _ => rfl)

end Reading
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
