module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Restart.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Testing
import Mathlib.Tactic.Linarith

/-! Test the moving fixed reader against its chain using signed approximants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet

open Critical MeasureTheory Reference Filter Stress
open Letter.Packet.Field
open Recovery.Letter.Restart.Symmetry (Group3)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical Topology

namespace Restart

variable {A : Type} [Fintype A] {m n : ℕ} {K : Channel (width m) A}
    {β : Group3 →* Equiv.Perm A} {μ : FieldLaw 2} {P Q U W : Reader A}
    {Δ a u κ δ r : ℝ}

open Letter.Packet.Sensor (step Approaches)

theorem Stable.signed_test [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (h : Stable μ Δ K q β U W a u κ δ)
    (hμ : ConformalLaw μ Δ) (ho : Spherical.SignedLaw μ)
    (hi : Meet.Mixing.Interior K) (hk : Symmetry.Compatible β K)
    (hu : Meet.Restart.Tight U) (he : Turns β U) (ht : Trial μ Δ K β U δ) :
    LocalTest μ Δ K U W δ := by
  refine ⟨h.actual.fixed,fun n hn => ?_⟩
  have he' : Symmetry.Covariant β U := he
  have hs : Symmetry.Almost β μ (chain Δ K U n) :=
    .of_forall fun ω g => he'.iterate hi hk Δ (n+1) g ω
  exact ht.contract hμ (signed_approximates hμ ho h.actual.narrow β) h.actual.inside
    (h.actual.margin.iterate h.actual.narrow.le hu Δ n)
    (at_origin h.equivariant) (at_origin hs) h.near hn

end Restart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet
end
