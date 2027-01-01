module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Passage
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Report
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Restart
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Match
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Together

/-! The whole forward interval of an accepted visit, read from
its actual starting sensor. Keep the local comparison on the tree
itself before taking any projection to a law. -/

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
theorem run (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) (hm : 0 < m) :
    ∀ᶠ a in atTop, ∀ k : ℕ, (∀ i, a ≤ i → i < a + (k+1) → P i) →
      ∀ n ≥ 4, (iterate Tip (Q a) k).output.Small n (domain n) ε := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (Tagged.stable h freq hψ hν hS)
  filter_upwards [(Chain.radius_top hm L).eventually (eventually_ge_atTop L₀)]
    with a ha k hs n hn
  have hw : combine (extent m k) (Chain.radius m L a) = Chain.radius m L (a + (k+1)) := by
    rw [Tag.extent_eq,Chain.radius_iterate,Chain.radius_iterate,← Function.iterate_add_apply,
      Nat.add_comm (k+1) a]
  have hr (σ : SpinConfiguration 2) :
      (iterate Tip (Q a) k).output.read σ = (Q (a + (k+1))).read σ := by
    rw [Tree.iterate_read,show Tip = Lookup.update ψ f g m z D from Lookup.rule ψ f g m z D]
    exact (Chain.Scale.Report.Gain.Carrier.Spin.Table.segment_read
      (hν := hν) (hS := hS) (h := h) (hψ := hψ) (D := D)
      (freq := freq) (g := g) (m := m) (z := z) P L a (k+1) σ hs).symm
  have hb := Tagged.comparison (Tag.ideal ν ψ f R h.continuous e freq)
    _ _ hw hr (u.calibrated L P (fun _ hi => hi) (a + (k+1))).2
  apply hL₀ _ (ha.trans (Nat.le_add_left _ _)) n hn
  rw [Tagged.original hν hS h hψ]
  exact (hb.mono (min_le_left _ _)).localAll _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact
end
