module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Remote.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Contract
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! Deleting a wall or closing it on its outer side preserves the original enclosure. -/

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

variable {q : Sphere} (hw : Enclosure F w q)

omit [Fintype κ] in
theorem inherit_inside {A B : ℝ} {i j : Item}
    (h : Ratio A B) (hf : Fragment A B i j) (hc : Inside A B q j) : Inside A B q i := by
  rw [Inside,hf.same]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left hf.last h.pos.le)).trans_lt hc

include hw hc
omit [Fintype κ] in
theorem keep_drop : Enclosure F (unmark F.ratio.val F.ratio.property g w) q := by
  refine ⟨hc.proper_drop hw.proper.tuned,hw.power,fun i => ?_⟩
  cases i using Fin.addCases with
  | left i =>
    obtain ⟨j,_,_,hj,_⟩ := hc.left i
    simpa only [unmark,join,Fin.append_left] using inherit_inside hc.ratio hj (hw.inside j)
  | right i =>
    obtain ⟨j,_,_,hj,_⟩ := hc.right i
    simpa only [unmark,join,Fin.append_right] using inherit_inside hc.ratio hj (hw.inside j)

omit [Fintype κ] in
theorem reach : radius (g.1-q.1) + g.2.val < q.2.val / F.protect := by
  have h := hw.inside a
  obtain ⟨hh,_,hl,_⟩ := hc.mark.bounds hc.ratio
  rw [Inside,hh] at h
  exact (add_le_add le_rfl (hl.trans (le_mul_of_one_le_left
    ((w.2 a).last_pos hc.ratio.large.le).le hc.ratio.one))).trans_lt h

omit [Fintype κ] in
include hf in
theorem keep_up (hp : Slot.Placement F (1/3)) (i : Fin F.ends.count) :
    Enclosure F (up F w g i) q := by
  refine ⟨hc.proper_right hw.proper.tuned hf hp i,hw.power,fun j => ?_⟩
  cases j using Fin.addCases with
  | left j =>
    obtain ⟨l,_,_,hj,_⟩ := hc.right j
    simpa only [up,join,Fin.append_left] using inherit_inside hc.ratio hj (hw.inside l)
  | right j =>
    simp only [up,join,Fin.append_right]
    let z := ((F.ends.inner i).at F.ends.unit g).2 j
    have ht : radius (z.center-g.1) + F.protect*z.last F.ratio.val < 3/4*g.2.val :=
      lower_template hf g i j
    refine lt_trans ?_ (reach hc hw)
    rw [add_comm (radius (g.1-q.1))]
    exact (add_le_add (triangle z.center g.1 q.1) le_rfl).trans_lt (by
      rw [add_right_comm]
      exact add_lt_add_left (ht.trans (mul_lt_of_lt_one_left g.2.property (by norm_num))) _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
