module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Tree.Route.Clear.Pit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Template
import Mathlib.Tactic.Linarith

/-! All contacts in a capped half are on the original side except those on the cap itself, which lie on the opposite side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear

open Finset Network Network.Flow
open Network.Flow.Mark.Tree (nodes mem_nodes nodes_join)
open Network.Flow.Room (Ratio Fragment triangle of_fit)
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open scoped Classical

variable {κ : Type} {F : Frame κ} {O Y : Flow.Family} {u : ℝ}
    {g : Flow.Sphere} {n : ℕ} {a : Fin O.1}

open Network.Flow.Room (socket LocalAt)
variable {N : Tuning κ} {x : Item} {y : Point 2}

variable (hf : Fit F) (hy : radius (y-x.center) ≤ F.pit N (socket x))
    (hc : Room.Cut F.protect F.ratio.val O g n a)
include hf hy

theorem inner_template (b : Fin F.ends.count)
    (hx : x ∈ nodes ((F.ends.inner b).at F.ends.unit g)) : hit y g = true := by
  apply pit_hit hf hy
  obtain ⟨i,rfl⟩ := mem_nodes.mp hx
  exact (Room.lower_template hf g b i).trans_le
    (mul_le_of_le_one_left g.2.property.le (by norm_num))

theorem outer_template (b : Fin F.ends.count)
    (hx : x ∈ nodes ((F.ends.outer b).at F.ends.unit g)) : hit y g = false := by
  apply pit_miss hf hy
  obtain ⟨i,rfl⟩ := mem_nodes.mp hx
  exact (add_le_add (le_mul_of_one_le_left g.2.property.le (by norm_num : (1:ℝ) ≤ 7/4))
    le_rfl).trans_lt (Room.upper_template hf g b i).1

include hc

theorem inner_pit (hx : x ∈ nodes (innerPart F.ratio.val g O)) : hit y g = true := by
  apply pit_hit hf hy
  obtain ⟨i,rfl⟩ := mem_nodes.mp hx
  obtain ⟨_,_,_,_,hs⟩ := hc.left i
  exact hs.localAt hc.ratio

theorem outer_pit (hx : x ∈ nodes (outerPart F.ratio.val F.ratio.property g O))
    (hm : x.marks = 0) : hit y g = false := by
  apply pit_miss hf hy
  have hs : Room.Outside F.protect F.ratio.val g x := by
    obtain ⟨i,rfl⟩ := mem_nodes.mp hx
    obtain ⟨_,_,_,_,hs⟩ := hc.right i
    exact hs
  rcases hs with hs|hs
  · exact (add_le_add (le_mul_of_one_le_left g.2.property.le hc.ratio.one) le_rfl).trans_lt hs
  have hh : x.hole F.protect = 0 := by
    cases x with
    | inl _ => rfl
    | inr _ => exact False.elim (Nat.succ_ne_zero _ hm)
  rw [hh] at hs
  exact False.elim (hs.not_ge (add_nonneg (Room.radial_pos ..)
    (mul_pos hc.ratio.pos g.2.property).le))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Tree.Route.Clear
end
