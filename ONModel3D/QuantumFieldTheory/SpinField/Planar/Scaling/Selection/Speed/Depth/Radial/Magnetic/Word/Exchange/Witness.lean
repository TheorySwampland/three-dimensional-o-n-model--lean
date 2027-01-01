module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Narrow.Paired

/-! Transport the coupled sensor pair to the channel and permutation action of the selected physical model. -/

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

open Letter.Packet.Field (Model)
variable [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m (A × Tag.Bits)}
    {p : RealTest} {a₀ : Spacing} {τ₀ : ℝ} {L N₀ : ℕ}
    {g₀ : ↥(box N₀) → RealTest}
    {D₀ : (Tag.Slot (Piece.Row q r) ↥(box N₀) → ℝ) → Law (A × Tag.Bits)}
local notation "z₀" => ((width m:ℝ)^Δ)
local notation "U" => Lookup.letters hν S h ψ freq g₀ m z₀ t D₀ L

omit [Nonempty A] in
theorem change {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {K K' : Reference.Channel (width m) (A × Tag.Bits)}
    {hk : Meet.Mixing.Interior K} {hk' : Meet.Mixing.Interior K'}
    {p : ℕ → ℤ → Reference.Letters (A × Tag.Bits)} {T : ℕ → ℕ}
    (he : K = K') (h : Sensors ν ψ e freq τ hk' β p l T) :
    Sensors ν ψ e freq τ hk β p l T := by
  subst K'
  exact h

set_option maxHeartbeats 1400000 in
theorem paired_sensors (u : Lookup.Rule hν hS h hψ freq δ τ g₀ m z₀ t D₀)
    (hwit : Lookup.Witness hν S p a₀ h ψ freq τ₀ g₀ t D₀ ρ v)
    (hρ : Adapted f R ρ) (hi : Invariant ψ)
    (hm : 0 < m) (hw : Meet.PositiveScale l w) (hN : Common l w N)
    (hl : l ≤ atTop) (hP : ∀ᶠ n in l, Chain.accepted ν g₀ m z₀ t L n) :
    Sensors ν ψ e freq τ v.interior v.U.letter (Scale.Report.layers U) l (Meet.Weight.actual w N) := by
  have hk : Compatible (bits ρ) (Lookup.channel ψ f g₀ m z₀ D₀) := by
    rw [← hwit.action,← hwit.channel]
    intro k
    rw [← v.sites k]
    exact v.U.rule k
  rw [hwit.action]
  exact change hwit.channel (sensors L u hρ hi hk hm hw hN hl hP)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
