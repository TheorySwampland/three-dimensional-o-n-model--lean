module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Compute the marked insertion at the bottom of a plain contact, before taking an integral. -/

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

include hf

theorem pair (hc : ClearAt F O g) (hp : Plain O)
    (hl : ∀ i, LocalAt F.protect F.ratio.val g (v.2 i))
    (he : nodes w = nodes O ∪ nodes v) :
    R w = Branch.leaf (word J O) * R v := by
  let f := Insertion.Tree.Route.rule T (token J) F.ratio y
  have hw : Mark.Tree.Evaluates F.protect F.ratio.val f (nodes w) (R w) :=
    evaluates f hf.one F.ratio_ge
  rw [he] at hw
  have hh := (Joint.Density.Wall.opening hf hc hp hl).graft hf.one F.ratio_ge hw
    (evaluates f hf.one F.ratio_ge)
  have ho : Mark.Tree.Evaluates F.protect F.ratio.val f (nodes O) (R O) :=
    evaluates f hf.one F.ratio_ge
  have hi := ho.clear (C := fun _ => False) (fun _ _ => id) (R v)
  rw [hh.unique hi hf.one F.ratio_ge,plain b L H D y D₁ hf hp hc.legal]

theorem attach (hc : ClearAt F O g) (hp : Plain O) (n : ℕ)
    (he : Enclosure F v (bottom F.ratio g n)) (hv : Plain v)
    (hs : w = join O (join (ring (bottom F.ratio g n) n) v)) :
    R w = Branch.leaf (word J O) *
      packet T F.ratio y (bottom F.ratio g n) (Branch.leaf (word J v)) n := by
  have hl (i) : LocalAt F.protect F.ratio.val g
      ((join v (ring (bottom F.ratio g n) n)).2 i) := by
    have ha := line_in F.ratio_ge g n
    cases i using Fin.addCases with
    | left i =>
      simp only [join,Fin.append_left]
      exact lt_of_lt_of_le ((he.inside i).localAt (of_fit hf)) ha.le
    | right i =>
      simp only [join,Fin.append_right]
      exact ring_local (of_fit hf) ha i
  rw [pair b L H D y D₁ hf hc hp hl (by rw [hs,nodes_join,
    nodes_join,nodes_join v,Finset.union_comm (nodes v)]),
    wrap b L H D y D₁ hf he,plain b L H D y D₁ hf hv he.proper.legal]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
