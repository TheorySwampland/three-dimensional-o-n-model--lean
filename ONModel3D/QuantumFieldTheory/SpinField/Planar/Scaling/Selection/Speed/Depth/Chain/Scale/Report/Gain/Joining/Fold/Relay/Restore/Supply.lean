module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Supply

/-! Use one accepted masked history for the entire lower sensor, its very next block, and every intermediate tower estimate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore

set_option maxHeartbeats 1500000

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Letter.Restart.Symmetry (Group3 Adapted Invariant bits)
open Recovery.Layer.Band.Tree (combine one)
open Selection.Letter.Packet.Field.Symmetry (Compatible)
open Meet.Restart
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t η : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} {ρ : Group3 →* Equiv.Perm A}

variable (L : ℕ)
local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L

theorem supply (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hρ : Adapted f R ρ) (hi : Invariant ψ) (hk : Compatible (bits ρ) K)
    (hm : 0 < m) (hw : Meet.PositiveScale l w) (hN : Common l w N)
    (hl : l ≤ atTop) (hP : ∀ᶠ n in l, P n) (hη : ε ≤ η) (d₀ : ℕ) :
    ∀ᶠ n in l, ∀ j ≤ Meet.Weight.actual w N n, ∀ s ≤ j,
      let a := Depth.move (-(j:ℤ)) (n+s)
      a+j = n+s ∧ d₀ ≤ Chain.radius m L a ∧
      Depth.move (-(j:ℤ)+1) (n+s) = a+1 ∧
      Exchange.Reads ν ψ e freq τ (bits ρ) (Q a) (U a) ∧
      Exchange.Reads ν ψ e freq τ (bits ρ)
        (one (Q a) m (Meet.Terminal.rule H)).output (U (a+1)) ∧
      Passive H (Q a) j η := by
  filter_upwards [Target.supply L u hm hw hN hl hP hη d₀,Contact.passage hN hw hP]
    with n hb ht j hj s hs
  intro a
  obtain ⟨ha,hL,_,_,hv⟩ := hb j hj s hs
  have hp : P a := (ht j hj s hs).2 a le_rfl (Nat.le_add_right ..)
  have he : Q (a+1) = (one (Q a) m (Meet.Terminal.rule H)).output := by
    simp only [Lookup.masked,Chain.report,hp,↓reduceIte]
    rfl
  refine ⟨ha,hL,?_,Exchange.reading L u hρ hi hk a,?_,hv⟩
  · unfold a Depth.move
    unfold Depth.move at ha
    omega
  rw [← he]
  exact Exchange.reading L u hρ hi hk _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Restore
end
