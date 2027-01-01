module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! The pointwise root observation of a marked family. Wrapping a chain is literal propagation of the whole branch. -/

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

def root (w : Family) := (Template.read L H).root (R w)

include hf

theorem plain (hw : Plain w) (hl : Legal F.protect F.ratio.val w.2) :
    R w = Branch.leaf (word J w) :=
  Insertion.Tree.Route.plain T (token J) y (of_fit hf) hw hl

theorem root_plain (hw : Plain w) (hl : Legal F.protect F.ratio.val w.2) :
    root b L H D y D₁ (F := F) w = H (word J w) := by
  rw [root,plain b L H D y D₁ hf hw hl]
  change H (word J w - 0) + L 0 = _
  rw [map_zero,sub_zero,add_zero]

theorem wrap (he : Enclosure F w g) (n : ℕ) :
    R (join w (ring g n)) = packet T F.ratio y g (R w) n := by
  let f := Insertion.Tree.Route.rule T (token J) F.ratio y
  have hw := evaluates (s := nodes w) f hf.one F.ratio_ge
  have hv := evaluates (s := nodes (join w (ring g n))) f hf.one F.ratio_ge
  change Mark.Tree.Evaluates _ _ f _ (R (join w (ring g n))) at hv
  rw [nodes_join,Finset.union_comm] at hv
  cases n with
  | zero =>
    rw [Mark.Tree.nodes_ring_zero,Finset.empty_union] at hv
    exact hv.unique hw hf.one F.ratio_ge
  | succ n =>
    rw [Mark.Tree.nodes_ring_succ] at hv
    refine Mark.Tree.wrapped hf.one F.ratio_ge ?_ hw hv
    intro i hi
    obtain ⟨a,rfl⟩ := Mark.Tree.mem_nodes.mp hi
    exact he.inside a

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
