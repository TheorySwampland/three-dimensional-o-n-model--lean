module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Reduction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Expand
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Induction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! An auxiliary local family preserves the cut, the positions and the legal socket of the active side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Insertion.Tree.Route (exterior upper_physical lower_physical)
open Insertion.Tree (Context)
variable {n : ℕ} {a : Fin w.1} (hc : Cut F.protect F.ratio.val w g n a) (he : F.ends = b.ends)
local notation "S" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "R₁" => Template.read L H
local notation "Z" => root b L H D y D₁ (F := F)
local notation "C" => clamp F (Book.entry D)

open Insertion.Tree.Route (base_printed)
variable {q : Sphere} {Z₀ : Family → J} {A₀ : (Fin F.ends.count × Fin F.ends.count) → J}
local notation "N₀" => unmark F.ratio.val F.ratio.property

structure Piece (F : Network.Flow.Frame κ) (q : Sphere) (Y : Family) : Prop where
  proper : Proper F Y
  here : ∀ i, LocalAt F.protect F.ratio.val q (Y.2 i)

variable {Y : Family} (hw : ClearAt F w q)
    (hp : Slot.Placement F (1/3))
    (hY : Piece F q Y)

omit [Fintype κ] in
include hw hY in
theorem piece_join : Proper F (join w Y) := hw.attach hY.proper hY.here

omit [Fintype κ] in
include hw hc hf hp in
theorem mobile_clear (p : P) : ClearAt F (mobile F q w g p) q := by
  unfold mobile
  cases h : hit q.1 g
  · exact Insertion.Tree.Route.Clear.right hc hw hf hp h p.2
  exact Insertion.Tree.Route.Clear.left hc hw hf hp h p.1

omit [Fintype κ] in
include hw hc hf hp in
theorem still_proper (p : P) : Proper F (still F q w g p) := by
  unfold still
  cases hit q.1 g
  · exact hc.proper_left hw.tuned hf hp p.1
  exact hc.proper_right hw.tuned hf hp p.2

omit [Fintype κ] in
include hw hc hY in
theorem mobile_nodes (p : P) :
    nodes (mobile F q (join w Y) g p) = nodes (join (mobile F q w g p) Y) := by
  unfold mobile
  cases h : hit q.1 g
  · exact (Insertion.Tree.Route.Clear.outer_cap hc hw hY.proper.legal hY.here ((F.ends.inner p.2).at F.ends.unit g)).trans (ite_eq_right (by simp [h]))
  exact (Insertion.Tree.Route.Clear.inner_cap hc hw hY.proper.legal hY.here ((F.ends.outer p.1).at F.ends.unit g)).trans (ite_eq_left h)

omit [Fintype κ] in
include hw hc hY in
theorem still_nodes (p : P) :
    nodes (still F q (join w Y) g p) = nodes (still F q w g p) := by
  unfold still
  cases h : hit q.1 g
  · exact (Insertion.Tree.Route.Clear.inner_cap hc hw hY.proper.legal hY.here ((F.ends.outer p.1).at F.ends.unit g)).trans (ite_eq_right (by simp [h]))
  exact (Insertion.Tree.Route.Clear.outer_cap hc hw hY.proper.legal hY.here ((F.ends.inner p.2).at F.ends.unit g)).trans (ite_eq_left h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
