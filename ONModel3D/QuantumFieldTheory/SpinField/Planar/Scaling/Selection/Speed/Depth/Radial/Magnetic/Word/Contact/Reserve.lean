module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Run

/-! Keep the actual sampled law, its repeated realization and every
terminal local comparison together, including one step past the
current base index on restart visits. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (Tree domain)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent iterate)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (drawn)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)

local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "Tip" => Meet.Terminal.rule («K» := K) H

set_option maxHeartbeats 900000 in
theorem reserve (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) (hm : 0 < m)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) {η : ℝ} (hη : ε ≤ η) :
    ∀ᶠ n in l, ∀ j ≤ Meet.Weight.actual w N n, ∀ s ≤ j,
      let a := Depth.move (-(j:ℤ)) (n+s)
      a+j = n+s ∧ (reader (Q a)).draw ν = U a ∧ Repeated (Chain.radius m L a) (Q a).read ∧
      ∀ k, k+1 ≤ j → ∀ H' ≥ 4, (iterate Tip (Q a) k).output.Small H' (domain H') η := by
  filter_upwards [passage hN hw (hP.and ((run L u hm).filter_mono hl))]
    with n hn j hj s hs
  intro a
  obtain ⟨he,hr⟩ := hn j hj s hs
  refine ⟨he,drawn hν hS h hψ freq g m z t D L a,
    Lookup.masked_repeated hν hS h hψ P freq g m z D L a,?_⟩
  intro k hk H' hh x hx
  exact ((hr a le_rfl (Nat.le_add_right _ _)).2 k
    (fun i hi hi' => (hr i hi (hi'.le.trans (Nat.add_le_add_left hk _))).1)
    H' hh x hx).trans hη

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
