module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Physical
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Model

/-! The channel appearing in the calibrated model is the actual lookup
channel. Use it on the whole original interval at every fixed restart. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Restart
open UniqueCFT.Report (Law)
open Radial.Magnetic.Word.Collar (Guarded)
open Letter.Packet.Field (Model)
open scoped Classical

private theorem change_channel {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {m : ℕ} {K K' : Channel (width m) A}
    {hK : Meet.Mixing.Interior K} {hK' : Meet.Mixing.Interior K'}
    {l : Filter ℕ} {ε : ℝ} {T : ℕ → ℕ} {q : ℕ → ℤ → Letters A}
    (he : K = K') (h : Guarded ν ε hK' l T q) : Guarded ν ε hK l T q := by
  subst K'
  exact h

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {c : Spacing} {Q : FieldLaw 2} {Δ : ℝ}
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {q r m L N : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ ξ θ t : ℝ} {g : ↥(box N) → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) ↥(box N) → ℝ) → Law (A × Tag.Bits)}
    {ρ : Group3 →* Equiv.Perm A} {v : Model Q Δ m (A × Tag.Bits)}
    {l : Filter ℕ} {w J : ℕ → ℝ}

theorem Witness.guarded (hv : Witness hν S p c h ψ ξ τ g t D ρ v)
    (u : Rule hν hS h hψ ξ θ (min τ (δ/2)) g m ((width m:ℝ)^Δ) t D)
    (hm : 0 < m) (hw : Meet.PositiveScale l w) (hJ : Common l w J) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, Chain.accepted ν g m ((width m:ℝ)^Δ) t L n) (a : ℕ) :
    Guarded ν ε v.interior l (Meet.Weight.actual w J)
      (fun s => Scale.Report.layers (letters hν S h ψ ξ g m ((width m:ℝ)^Δ) t D L) (s+a)) :=
  change_channel hv.channel (Radial.Magnetic.Word.Collar.physical L u hm hw hJ hl hP a)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup
