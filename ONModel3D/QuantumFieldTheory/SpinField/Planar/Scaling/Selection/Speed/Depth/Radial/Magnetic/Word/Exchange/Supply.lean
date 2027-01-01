module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sensors

/-! Obtain paired sensors from the genuine successive masked histories, using acceptance on the entire shorter interval. -/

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

variable (L : ℕ)
local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L

theorem reading (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hρ : Adapted f R ρ) (hi : Invariant ψ) (hk : Compatible (bits ρ) K) (s : ℕ) :
    Reads ν ψ e freq τ (bits ρ) (Q s) (U s) := by
  have hu := Target.actual_reader L u s
  exact ⟨hu,hu.2.1,masked_turn hν hS h hψ hρ hi P freq hk L s,
    drawn hν hS h hψ freq g m z t D L s⟩

set_option maxHeartbeats 1200000 in
theorem sensors (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hρ : Adapted f R ρ) (hi : Invariant ψ) (hk : Compatible (bits ρ) K)
    (hm : 0 < m) (hw : Meet.PositiveScale l w) (hN : Common l w N)
    (hl : l ≤ atTop) (hP : ∀ᶠ n in l, P n) :
    Sensors ν ψ e freq τ H (bits ρ) (fun n i => U (Depth.move i n)) l (Meet.Weight.actual w N) := by
  intro L₀
  have h₀ := Contact.passage hN hw (hP.and
    (((Chain.radius_top hm L).mono_left hl).eventually_ge_atTop L₀))
  filter_upwards [h₀] with s hs j hj
  let n := Depth.move (-((j+1:ℕ):ℤ)) s
  have he : n+(j+1) = s := (hs (j+1) hj 0 (Nat.zero_le _)).1
  obtain ⟨hp,hL⟩ := (hs (j+1) hj 0 (Nat.zero_le _)).2 n le_rfl (Nat.le_add_right ..)
  have ht : Depth.move (-(j:ℤ)) s = n+1 := by unfold Depth.move; omega
  rw [ht]
  refine ⟨Chain.radius m L n,hL,Q n,Q (n+1),?_,reading L u hρ hi hk _,reading L u hρ hi hk _⟩
  simp only [Lookup.masked,Chain.report,hp,↓reduceIte]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
