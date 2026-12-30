module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Testing
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Tile

/-! The actual initial probability table is a finite, equivariant
readout. Its zero-field row gives an invariant constant probability. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval

open Reference MeasureTheory Critical
open Selection.Letter.Packet.Field
open Meet.Restart.Tagged
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (Group3 bits Adapted Invariant)
open UniqueCFT.Report (Law)

variable {A : Type} [Fintype A] {φ : Group3 →* Equiv.Perm A}

theorem zero_invariant {T : Reader A} (hT : FiniteReadout φ T) (g : Group3) (a : A) :
    (T.law 0).mass ((φ g).symm a) = (T.law 0).mass a := by
  have hz : Omit.transform g 0 = 0 := by ext; rfl
  simpa only [hz] using hT.2 g 0 a

variable [MeasurableSpace A] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d : ℝ}

theorem initial (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (ha : Adapted f R φ) (hi : Invariant ψ) (freq : ℝ) :
    FiniteReadout (bits φ) (reader h ψ freq) := by
  constructor
  · intro a
    let X : Sphere.Row := {
      index := Option (Piece.Row q r) × Fin 2
      color := Prod.snd
      test := Tag.menu ψ f
      rule := fun x => (Tag.channel e R freq x).mass a
      continuous := Tag.channel_continuous e R freq h.continuous a }
    have hm (i : X.index) : Stair.Interior (X.test i) := Tag.tests_zero hψ h.zero i.1
    exact ⟨X,⟨fun i => Recovery.Letter.Restart.compact (hm i),hm⟩,fun _ => rfl⟩
  intro g ω a
  simpa only [Letter.Packet.Field.origin,Omit.site_zero] using
    Letter.Packet.Field.Symmetry.initial h ha hi freq g ω 0 a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval
