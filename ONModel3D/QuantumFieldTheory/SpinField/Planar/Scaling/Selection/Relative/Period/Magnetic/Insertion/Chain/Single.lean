module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Graft
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Refine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Density.Socket
import Mathlib.Tactic.Abel

/-! An isolated contact refines exactly its own magnetic leg, leaving the surrounding chains unchanged. -/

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

open Tree.Route.Refine (nodes_yield)
open Network.Flow.Mark.Tree (mem_nodes nodes_leaf nodes_ring_zero)
open Critical (Spacing)
variable (hc : ClearAt F O g) {N : Tuning κ}

omit [Fintype κ] in
include hf hc in
theorem untouched (i : Fin O.1) : (g,O.2 i) ∉ Touches F.protect := by
  rintro ⟨hm,ht⟩
  rw [radius_flip,add_comm (F.protect * _)] at ht
  rcases hc.clear i with he|he
  · exact he.not_ge (ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((O.2 i).first_le F.ratio_ge) hf.pos.le)))
  have hz : (O.2 i).hole F.protect = 0 := by
    cases hh : O.2 i with
    | inl i => rfl
    | inr i => rw [hh] at hm; exact (Nat.succ_ne_zero _ hm).elim
  rw [hz] at he
  exact (add_pos_of_nonneg_of_pos (radial_pos ..) g.2.property).not_gt he

omit [Fintype κ] in
include hf in
theorem touches (g : Sphere) (c : Fin 2) :
    (g,Sum.inl (g.1,g.2,c)) ∈ Touches F.protect := by
  refine ⟨rfl,?_⟩
  change radius (g.1-g.1) ≤ F.protect*g.2.val + g.2.val
  rw [radial_zero]
  exact (add_pos (mul_pos hf.pos g.2.property) g.2.property).le

include hf hc

omit [Fintype κ] in
theorem one_touch (c : Fin 2) :
    touching F.protect (join O (leaf (g,c)),g) = 1 := by
  rw [touching,sift_card]
  change (∑ i : Fin (O.1+1), if (g,Fin.append O.2 (leaf (g,c)).2 i) ∈ Touches F.protect
    then (1:ℕ) else 0) = 1
  rw [Fin.sum_univ_add]
  simp only [leaf,Fin.append_left,Fin.append_right,untouched hf hc,ite_false,sum_const_zero,zero_add,
    Fin.sum_univ_one]
  exact ite_eq_left (touches hf g c)

omit [Fintype κ] in
theorem own_nodes (c : Fin 2) (hm : Margins F N) :
    nodes (each (Network.Flow.yield F.protect (F.finer N.soft)) g (join O (leaf (g,c)))) =
      nodes (F.husk N ((O,g,c),0)) := by
  have hs : bottom F.ratio g 0 = g :=
    Prod.ext rfl (Subtype.ext ((bottom_val _ _ _).trans (by rw [pow_zero,inv_one,one_mul])))
  rw [hm.husk_eq,hs,nodes_yield,nodes_join,nodes_join,nodes_join,nodes_ring_zero,empty_union,
    image_union,image_congr (f := Network.Flow.yield F.protect (F.finer N.soft) g)
      (g := id) (s := nodes O) (fun i hi => by
        obtain ⟨j,rfl⟩ := mem_nodes.mp hi
        exact ite_eq_right (untouched hf hc j)),
    image_id]
  have hn (z : Sphere) : nodes (leaf (z,c)) = {Sum.inl (z.1,z.2,c)} := nodes_leaf (z.1,z.2,c)
  rw [hn,leafAt,hn,image_singleton,Network.Flow.yield,
    ite_eq_left (touches hf g c)]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
