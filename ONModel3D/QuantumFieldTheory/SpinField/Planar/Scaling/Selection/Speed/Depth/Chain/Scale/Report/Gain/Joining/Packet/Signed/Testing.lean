module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Packet.Signed.Functions

/-! Use equivariant approximants at the moving field under the finite internal action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical (SignedLaw)
open Critical MeasureTheory Filter Stress NonGaussian Reference
open Recovery.Letter.Restart.Symmetry (Group3)
open Recovery.Smooth.Exterior (information_mono)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Tagged
open Recovery.Letter
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {μ : FieldLaw 2} {m : ℕ}
    {Δ a u δ : ℝ} {φ : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    {W U : Reader A}

theorem signed_approximates (hμ : ConformalLaw μ Δ) (ho : SignedLaw μ)
    (ha : a < 1/2) (φ : Group3 →* Equiv.Perm A) : Approximates μ a φ := by
  intro P hi he
  obtain ⟨X,hX,h₁,h₂⟩ := signed_functions hμ ho ha hi (φ := φ) he
  exact ⟨X,fun n => ⟨hX n,h₁ n⟩,h₂⟩

theorem Realizes.signed_contraction [MeasurableSpace A] [MeasurableSingletonClass A] {q : Letters A}
    (hw : Realizes μ Δ K q W a) (hμ : ConformalLaw μ Δ) (ho : SignedLaw μ)
    (he : Symmetry.Almost φ μ W) (hk : Symmetry.Compatible φ K) (hc : Symmetry.Cell K)
    (ht : Trial μ Δ K φ U δ) (hn : Near μ U δ W) (hu : a ≤ u) (hu' : u < 1/2) :
    Contraction μ u φ (G Δ K W) :=
  ht.contraction hμ (signed_approximates hμ ho hu' φ) hu'.le (hw.inside.mono hu)
    he (hw.margin.mono hu) hk hc hn hw.positive

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
