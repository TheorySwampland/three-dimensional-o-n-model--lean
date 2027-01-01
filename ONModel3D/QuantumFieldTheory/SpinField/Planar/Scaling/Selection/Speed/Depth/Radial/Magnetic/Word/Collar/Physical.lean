module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Table.Visit

/-! Check the physical visit hypotheses simultaneously at all depths in the moving window, including a fixed restart lag. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar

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



open Meet.Weight (actual)

set_option maxHeartbeats 800000 in
theorem physical (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) (hm : 0 < m)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (d₀ : ℕ) :
    Guarded ν ε H l (actual w N) (fun s i => U (Depth.move i (s+d₀))) := by
  have hv := Chain.Scale.Report.Gain.Carrier.Spin.Table.visits u hm L
  intro B
  filter_upwards [segment hN hw (hP.and (hv.filter_mono hl)) B d₀]
    with s hs i hi k hk n hn
  let a := Depth.move i (s+d₀)
  have hh := hs i hi
  have ht : a ≤ a + B * actual w N s := Nat.le_add_right ..
  exact (hh a le_rfl ht).2 k
    (fun j hj hj' => (hh j hj (hj'.le.trans (Nat.add_le_add_left hk _))).1) n (by omega)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Collar
end
