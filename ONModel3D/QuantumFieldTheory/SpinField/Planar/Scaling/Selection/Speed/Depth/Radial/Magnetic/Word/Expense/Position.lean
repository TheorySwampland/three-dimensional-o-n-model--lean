module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Entry.Opening
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Original.Bundle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Intermediate magnetic rings need only a polynomial minimum radius and membership in the common bottom box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense

open Critical hiding halfTurn
open Finset Reference TreeJet
open Stress.Fixed.Construction.Mesh.Root
open Block (width center region)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Survey (thickness extentBox)
open Layout (smallBox budget depth cell reach inner outer hub)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] {m j d L b t r g : ℕ}
    {K : Channel (width m) A} {p x : Site}
local notation "S" => box (extentBox m j)
local notation "B" => budget m 1
local notation "R" => Layout.report m j d p
local notation "c" => Entry.cost 1 j

structure Position (m j d : ℕ) (p : Site) : Prop where
  room : Layout.Room m j d
  upper : d ≤ width m * width m^j
  nearby : ‖p‖ ≤ (smallBox m j : ℝ)
  large : 25 * width m ≤ j

namespace Position

variable (h : Position m j d p)
include h

theorem positive : 1 ≤ j := by
  have := h.large
  have := h.room.base
  omega

theorem depth_le : depth m j d + 1 ≤ j := by
  have hb := h.room.base
  have hc := h.room.bounds.1
  rw [Layout.cell,width_extent,thickness,max_eq_right h.positive] at hc
  have he : width m ≤ 32 * j^4 :=
    (show width m ≤ j by have := h.large; omega).trans
      ((Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) j).trans (Nat.le_mul_of_pos_left _ (by decide)))
  by_contra! hn
  have hd := h.upper
  rw [mul_comm (width m)] at hd
  exact (Nat.pow_lt_pow_right hb hn).not_ge (Nat.le_of_mul_le_mul_right
    ((Nat.mul_le_mul_left _ he).trans (hc.trans hd)) (Block.width_pos _))

theorem degree : j^3 ≤ Layout.reach m j d ∧ 2*Layout.reach m j d + 1 ≤ j^5 := by
  obtain ⟨h₁,h₂⟩ := h.room.size
  rw [thickness,max_eq_right h.positive] at h₁ h₂
  refine ⟨(Nat.pow_le_pow_right h.positive (show 3 ≤ 4 by decide)).trans
    ((Nat.le_mul_of_pos_left _ (by decide : 0 < 12)).trans h₁),?_⟩
  rw [pow_succ,mul_comm _ j]
  have he := Nat.mul_le_mul_right (j^4) h.large
  have hh : 25*width m*j^4 = 2*(12*width m*j^4)+width m*j^4 := by ring
  omega

theorem window : outer m j d p ⊆ S := by
  intro x hx
  refine mem_box_norm.mpr ((norm_le_norm_sub_add x p).trans
    ((add_le_add (h.room.limit hx) h.nearby).trans ?_))
  have he : d + smallBox m j ≤ extentBox m j := by
    refine (Nat.add_le_add_right h.upper _).trans ?_
    rw [smallBox,extentBox,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  exact (add_le_add (half_le_self (Nat.cast_nonneg (α := ℝ) d)) le_rfl).trans
    (by exact_mod_cast he)

theorem point : p ∈ S :=
  h.window (show p ∈ outer m j d p from by
    have hx := h.room.within (p := p) (x := p) (by rw [sub_self,norm_zero]; positivity)
    unfold Layout.inner at hx
    unfold outer
    exact Finset.map_subset_map.mpr (Critical.Cut.box_subset
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.div_le_self ..)) _)) hx)

theorem origin : ‖Layout.origin m j d p‖ ≤ Real.exp (B*(j:ℝ)) := by
  have hc : hub m j d p ∈ outer m j d p :=
    (Block.mem_move_box _ _ _).mpr (by rw [sub_self,norm_zero]; positivity)
  have hu := (mem_box_norm.mp (h.window hc)).trans (Layout.extent_le m 1 h.positive)
  have he := Block.center_dist 0 (Layout.cell m j d) (Layout.origin m j d p) 0
  rw [show center 0 (Layout.cell m j d) 0 = 0 by simp [center],dist_zero_right,sub_zero] at he
  exact (le_mul_of_one_le_left (norm_nonneg _)
    (Nat.one_le_cast.mpr (Block.width_pos _))).trans (he.ge.trans hu)

theorem size : (Layout.reach m j d:ℝ) ≤ Real.exp (B*(j:ℝ)) := by
  refine le_trans ?_ (Layout.extent_le m 1 h.positive)
  apply Nat.cast_le.mpr
  have hh := (Layout.Room.scale (m := m) (j := j) (d := d)).1
  have he := Nat.le_mul_of_pos_right (Layout.reach m j d) (Block.width_pos (Layout.cell m j d))
  refine (show Layout.reach m j d ≤ d by omega).trans (h.upper.trans ?_)
  exact Nat.mul_le_mul_right _ (by omega)

theorem annular (hc : Meet.Mixing.Interior K) :
    Entry.Single K j c S (↑(outer m j d p) \ ↑(Layout.inner m j d p)) R := by
  refine ⟨h.depth_le,(Layout.ring_card ..).trans ?_,
    fun _ hy => h.window (Layout.inputs_sides hc hy).1,
    fun _ hy => Layout.inputs_sides hc hy⟩
  rw [Entry.cost,pow_mul]
  exact Nat.pow_le_pow_left h.degree.2 _

theorem within (hc : Meet.Mixing.Interior K) : Entry.support K R ⊆ S :=
  (h.annular hc).within

theorem packet (hc : Meet.Mixing.Interior K) :
    Entry.Single K j c S ↑(outer m j d p) R :=
  (h.annular hc).mono Set.sdiff_subset le_rfl

omit h in
theorem budget_le : j ≤ B*j :=
  Nat.le_mul_of_pos_left _ (by unfold budget; omega)

end Position

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense
end
