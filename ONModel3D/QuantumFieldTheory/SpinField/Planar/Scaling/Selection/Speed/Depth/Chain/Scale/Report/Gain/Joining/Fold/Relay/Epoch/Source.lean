module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Epoch.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Witness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use both masked levels of the selected model with its actual channel, representation and shifted row sequence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Invariant bits)
open Recovery.Layer.Band.Tree (combine one)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open TreeJet (late late_high)
open Meet.Weight (actual)
open UniqueCFT.Report (Law)
open scoped Classical

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t θ η : ℝ} {g : J → RealTest}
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
theorem transport {β : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {K K' : Reference.Channel (width m) (A × Tag.Bits)}
    {hk : Meet.Mixing.Interior K} {hk' : Meet.Mixing.Interior K'}
    {p : ℕ → ℤ → Reference.Letters (A × Tag.Bits)} {T : ℕ → ℕ} {s : ℕ}
    (he : K = K') (h : Sensors ν ψ e freq τ hk' β p l T L s θ η) :
    Sensors ν ψ e freq τ hk β p l T L s θ η := by
  subst K'
  exact h

theorem source (u : Lookup.Rule hν hS h hψ freq δ τ g₀ m z₀ t D₀)
    (hwit : Lookup.Witness hν S p a₀ h ψ freq τ₀ g₀ t D₀ ρ v)
    (hρ : Adapted f R ρ) (hi : Invariant ψ)
    (hm : 0 < m) (hw : Meet.PositiveScale l w) (hN : Depth.Common l w N)
    (hl : l ≤ atTop) (hP : ∀ᶠ n in l, Chain.accepted ν g₀ m z₀ t L n) (s : ℕ)
    (hθ : ε ≤ θ) (hη : ε ≤ η) :
    Sensors ν ψ e freq τ v.interior v.U.letter
      (fun n i => Scale.Report.layers U (n+s) i) l (actual w N) L s θ η := by
  have hk : Compatible (bits ρ) (Lookup.channel ψ f g₀ m z₀ D₀) := by
    rw [← hwit.action,← hwit.channel]
    intro k
    rw [← v.sites k]
    exact v.U.rule k
  rw [hwit.action]
  exact transport hwit.channel (sensors L u hρ hi hk hm hw hN hl hP s hθ hη)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Epoch
end
