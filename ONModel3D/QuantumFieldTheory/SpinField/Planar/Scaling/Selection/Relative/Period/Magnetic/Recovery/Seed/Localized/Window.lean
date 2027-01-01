module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Place.Nodes
import Mathlib.Tactic.Linarith

/-! The exterior obtained by placing a single point in each satellite slot has exactly the prescribed centers and the common enlarged unit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized

open Network Network.Flow Network.Flow.Mark
open Speed.Depth.Radial.Magnetic.Word
open Critical (Spacing)
open QFTInfra.Foundation (Point radius)
open Filter Finset
open scoped Topology Classical

variable {A B : ℝ} {w : Family} {t u : Leg}

open Placement (Layout)
open Slot (scale scale_val scale_le_one scale_lattice Mass Room)
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing)
open Recovery.Local (multiply)
variable {κ : Type} {F : Network.Flow.Frame κ} {q : ℝ}
    {k n j l : ℕ} {x : Fin k → Point 2} {η : Wide}

open Initial.Place (act)
open Mark.Tree (nodes mem_nodes nodes_join nodes_leaf)
open Slot (point)

variable {γ : ℝ} (h : Plan F q x j l) (r : Room F q η γ)
    (p : Slot.Placement F q) (c : Fin k → Fin 2)

local notation "E" => exteriorWord x c (orbitUnit F j)
local notation "B₀" => h.layout 0 ∅
local notation "τ" => ((0,scale F l) : Sphere)

theorem Plan.nodes_tail (z : Slot.Local F q) (i : Fin k) :
    nodes ((B₀).families (Fin.cons z (r.centerLeg p ∘ c)) i.succ) =
      {act τ ((E).2 i)} := by
  rw [Layout.families,Fin.cons_succ,Function.comp_apply,
    Initial.Place.nodes ((B₀).center i.succ,(B₀).scale i.succ)]
  have hh : nodes (r.centerLeg p (c i)).val = {Sum.inl ((0,F.ends.unit,c i) : Leg)} :=
    nodes_leaf (0,F.ends.unit,c i)
  rw [hh,image_singleton]
  have ht : (B₀).scale i.succ = scale F l * scale F j := by
    simp only [Plan.layout,Plan.lengths,Fin.cons_succ,Plan.depth,notMem_empty,ite_false]
  rw [ht]
  have hs : ((scale F l * scale F j) * F.ends.unit) =
      scale F l * (scale F j * F.ends.unit) := Subtype.ext (mul_assoc _ _ _)
  refine congrArg (fun a : Item => ({a} : Finset Item)) ?_
  change Sum.inl ((scale F l * scale F j).val • (0 : Point 2) + (scale F l).val • x i,
    scale F l * scale F j * F.ends.unit,c i) =
    (Sum.inl ((scale F l).val • x i + 0,scale F l * (scale F j * F.ends.unit),c i) : Item)
  rw [smul_zero,zero_add,add_zero,hs]

theorem Plan.nodes (z : Slot.Local F q) :
    (nodes (join E z.val)).image (act τ) =
      nodes ((B₀).assemble (Fin.cons z (r.centerLeg p ∘ c))).val := by
  change _ = Mark.Tree.nodes (Placement.stack ((B₀).families (Fin.cons z (r.centerLeg p ∘ c))))
  rw [nodes_join,image_union,Placement.stack,nodes_join,union_comm]
  refine congrArg₂ (· ∪ ·) (Initial.Place.nodes τ z.val).symm ?_
  ext a
  rw [mem_image,Initial.Place.stack_mem]
  simp_rw [h.nodes_tail r p c z,mem_singleton]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨t,rfl⟩ := mem_nodes.mp hi
    exact ⟨t,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨_,mem_nodes.mpr ⟨i,rfl⟩,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
