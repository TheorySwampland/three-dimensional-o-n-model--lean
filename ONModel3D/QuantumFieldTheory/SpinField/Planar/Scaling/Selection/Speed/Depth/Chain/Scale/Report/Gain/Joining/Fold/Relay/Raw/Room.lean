module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Raw.Parent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same support radius for all stopping layers and every displacement of the initial cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw

open Critical Finset WordJet PowerSeries Reference Network
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Stress.Insertion.Radial (Word)
open Layout (point mark mesh height)
open Compare (fine coarse fineRead coarseRead fineSite coarseSite)
open TreeJet (Kernel Model report)
open Exchange.Lift (view)
open scoped Classical

set_option maxRecDepth 4096
set_option maxHeartbeats 1900000

variable {A X κ : Type} [Fintype A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i D k l : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {ε : ℝ}
    {E : ℤ → Expansion ℕ A X} {s : ℕ} {x : X} {lab : Fin 2 → A → ℝ}


open Recovery.Layer.Band.Tree (combine le_combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width_pos)

theorem room (h : Layout.Context K N j B n p R ρ F b ε r) :
    Layout.initial p j ⊆ box (combine (Layout.size m j) m) := by
  have hz := h.plan.start
  have hs := hz.placed.fits (hz.placed.initial_inside hz.inserted)
  exact hs.trans (Critical.Cut.box_subset (le_combine _ _))

theorem bounded_size (h : Layout.Context K N j B n p R ρ F b ε r)
    (hD : TreeJet.Layout.budget m N ≤ D) :
    j^2 ≤ Layout.size m j ∧ Layout.size m j ≤ ⌈Real.exp (D*(j:ℝ))⌉₊ :=
  ⟨inserted h.plan.start,Nat.cast_le (α := ℝ) |>.mp
    ((Layout.size_bound hD).trans (Nat.le_ceil _))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Raw
end
