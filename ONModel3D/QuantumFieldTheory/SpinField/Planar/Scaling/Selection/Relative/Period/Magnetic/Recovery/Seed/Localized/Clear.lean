module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Seed.Localized.Reinsert
import Mathlib.Tactic.Linarith

/-! Each satellite slot avoids the full unit ball in the frame of the central slot. This uses the Euclidean distance to the central point, independently of the ambient cube norm. -/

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

open Full (frame others mem_others)
open Mark.Tree (nodes mem_nodes)
open Placement (empty)
open Initial.Place (Clear)
open Current.Multiple (radius_le_norm)

variable (h : Plan F q x j l) (hA : 1 ≤ F.protect)
local notation "L" => h.layout 0 ∅

include hA

theorem Plan.clear (z : Fin (k+1) → Slot.Local F q) (i : Fin k) {a : Item}
    (ha : a ∈ nodes ((L).families z i.succ)) :
    Clear F (frame L 0) a := by
  obtain ⟨t,ht⟩ := mem_nodes.mp ha
  have hs := Placement.inside_place (z i.succ).property ((L).center i.succ) ((L).scale i.succ) t
  change ‖(((L).families z i.succ).2 t).center - (L).center i.succ‖ +
    F.protect * (((L).families z i.succ).2 t).last F.ratio.val < ((L).scale i.succ).val * q at hs
  rw [ht] at hs
  have hp := mul_pos (zero_lt_one.trans_le hA) (Item.last_pos F.ratio_ge a)
  have hm : ((L).scale i.succ).val = (scale F l).val * (scale F j).val := by
    simp only [Plan.layout,Plan.lengths,Fin.cons_succ,Plan.depth,notMem_empty,ite_false]
    rfl
  rw [hm] at hs
  have ht := Diagram.radius_triangle ((L).center i.succ) a.center 0
  rw [sub_zero,sub_zero,radius_flip ((L).center i.succ) a.center] at ht
  have hc : radius ((L).center i.succ) = (scale F l).val * radius (x i) :=
    Stress.Geometry.radius_smul (scale F l).property.le (x i)
  have he := mul_lt_mul_of_pos_left (h.spread.gap i) (scale F l).property
  rw [mul_add,mul_one,mul_left_comm _ (2:ℝ)] at he
  have hq := mul_lt_of_lt_one_right (mul_pos (scale F l).property (scale F j).property)
    (show q < 1 by linarith only [h.upper])
  left
  change (scale F l).val + F.protect * a.last F.ratio.val < radius (a.center - 0)
  rw [sub_zero]
  linarith only [hs,hp,ht,hc,he,hq,radius_le_norm (a.center-(L).center i.succ)]

theorem Plan.socket (z : Fin (k+1) → Slot.Local F q) :
    Book.Remote F (Full.socket L z 0 empty) := by
  have hv : Initial.Place.Valid F (others L z 0 empty) := (Full.exterior_empty F q).join hA _
  obtain ⟨m,hm⟩ := (L).period 0
  refine Initial.Place.remote hv (q := frame L 0) hm (fun i => ?_)
  have he := (mem_others L z 0 empty _).mp (mem_nodes.mpr ⟨i,rfl⟩)
  rcases he with he | ⟨j,hj,he⟩
  · obtain ⟨t,_⟩ := mem_nodes.mp he
    exact Fin.elim0 t
  cases j using Fin.cases with
  | zero => exact (hj rfl).elim
  | succ j => exact h.clear hA z j he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Seed.Localized
end
