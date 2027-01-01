module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Bypass
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Nodes
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Extract a local test reading on the side of the cut which contains the origin. -/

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

open Insertion.Tree.Route.Remote
variable {q : ℝ} (hu : q < 1/2) (hw : Book.Remote F w) {Y : Family} (hy : Slot.ValidLocal F q Y)
local notation "V" => (fun w => L (Branch.base (R w)))

theorem same {v W : Family} (h : nodes v = nodes W) :
    sample b L H D D₁ y F v = sample b L H D D₁ y F W := by
  unfold Insertion.Tree.Route.sample Insertion.Tree.Route.value
  rw [h]

include hc hf he hu hw hy

theorem graft :
    V (join w Y) = V (join (unmark F.ratio.val F.ratio.property g w) Y) -
      ∑ p : P, (if hit 0 g then V (join (down F w g p.1) Y) else V (join (up F w g p.2) Y)) *
        (C p * (if hit 0 g then V (up F w g p.2) else V (down F w g p.1))) := by
  dsimp only
  rw [bypass_read b L H D y D₁ hf (cut_join hc hw hf hu hy) he,
    same b L H D y D₁ (F := F) (dropped_nodes hc hw hf hu hy)]
  refine congrArg (fun z : J => V (join (unmark F.ratio.val F.ratio.property g w) Y) - z)
    (sum_congr rfl fun p _ => ?_)
  have hi := inner_cap hc hw hf hu hy ((F.ends.outer p.1).at F.ends.unit g)
  have ho := outer_cap hc hw hf hu hy ((F.ends.inner p.2).at F.ends.unit g)
  unfold down up
  cases hh : hit 0 g <;> simp only [hh,Bool.false_eq_true,ite_false,ite_true] at hi ho ⊢ <;>
    rw [same b L H D y D₁ (F := F) hi,same b L H D y D₁ (F := F) ho] <;> ac_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
