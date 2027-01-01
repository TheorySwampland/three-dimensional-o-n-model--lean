module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Supply

/-! On the retained interval the observed parent is exactly the block output of the selected child. Keep the two sensors together with the laws they generate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Invariant bits)
open Recovery.Layer.Band.Tree (combine one)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (masked_turn drawn)
open Chain.Scale.Report.Gain.Carrier.Spin (Covariant)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} {ρ : Group3 →* Equiv.Perm A}

structure Reads (ν : ProbabilityMeasure (SpinConfiguration 2)) (ψ : RealTest)
    (e : Tag.Gain) (freq τ : ℝ) (β : Group3 →* Equiv.Perm (A × Tag.Bits))
    {L : ℕ} (P : Sensor (A × Tag.Bits) 0 L) (v : Reference.Letters (A × Tag.Bits)) : Prop where
  admissible : Chain.Admissible ν ψ e freq τ P
  repeated : Repeated L P.read
  covariant : Covariant β (reader P)
  draw : (reader P).draw ν = v

def Sensors (ν : ProbabilityMeasure (SpinConfiguration 2)) (ψ : RealTest)
    (e : Tag.Gain) (freq τ : ℝ) {K : Reference.Channel (width m) (A × Tag.Bits)}
    (hc : Meet.Mixing.Interior K) (β : Group3 →* Equiv.Perm (A × Tag.Bits))
    (q : ℕ → ℤ → Reference.Letters (A × Tag.Bits)) (l : Filter ℕ) (N : ℕ → ℕ) :=
  ∀ L₀, ∀ᶠ s in l, ∀ j < N s, ∃ L ≥ L₀, ∃ P : Sensor (A × Tag.Bits) 0 L,
    ∃ Q : Sensor (A × Tag.Bits) 0 (combine m L),
      Q = (one P m (Meet.Terminal.rule hc)).output ∧
      Reads ν ψ e freq τ β Q (q s (-(j:ℤ))) ∧
      Reads ν ψ e freq τ β P (q s (-((j+1:ℕ):ℤ)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
