module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Rotation
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-!
# Real form of a weight in a rotation multiplet

A pair (x,y) represents the real and imaginary parts of one vector.
The two equations for the last axis are the real form of its weight
equation. Interchanging x and y reverses the weight.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}
variable {β t : ℝ}

structure Pair (A : Action W) (β t : ℝ) (x y : W) : Prop where
  left : A.casimir x = β • x
  right : A.casimir y = β • y
  first : A.T 2 x = t • y
  second : A.T 2 y = -(t • x)
  ne : x ≠ 0 ∨ y ≠ 0

def Weight (A : Action W) (β t : ℝ) : Prop := ∃ x y, A.Pair β t x y

theorem Pair.swap (h : A.Pair β t x y) : A.Pair β (-t) y x :=
  ⟨h.right,h.left,by rw [h.second,neg_smul],by rw [h.first,neg_smul,neg_neg],h.ne.symm⟩

theorem Weight.neg (hw : A.Weight β t) : A.Weight β (-t) := by
  obtain ⟨x,y,h⟩ := hw
  exact ⟨y,x,h.swap⟩

theorem Pair.square (h : A.Pair β t x y) :
    A.T 2 (A.T 2 x) = -(t^2 • x) := by
  rw [h.first,map_smul,h.second,smul_neg,smul_smul,sq]

theorem Pair.bound (hw : A.Pair β t x y) (hb : A.Radial B) (h : A.Law) (hx : x ≠ 0) :
    t^2 ≤ β := by
  have hu : B (A.T 2 x) (A.T 2 x) ≤ ∑ i, B (A.T i x) (A.T i x) :=
    Finset.single_le_sum (f := fun i => B (A.T i x) (A.T i x))
      (fun i _ => hb.toPositive.nonneg _) (Finset.mem_univ _)
  rw [← hb.casimir_square h,hw.left,hb.skew h,hw.square,map_neg,neg_neg,
    map_smul,map_smul,smul_eq_mul,smul_eq_mul] at hu
  exact le_of_mul_le_mul_right hu (hb.pos _ hx)

theorem Weight.bound (hw : A.Weight β t) (hb : A.Radial B) (h : A.Law) :
    t^2 ≤ β := by
  obtain ⟨x,y,hp⟩ := hw
  rcases hp.ne with hx|hy
  · exact hp.bound hb h hx
  simpa only [neg_sq] using hp.swap.bound hb h hy

theorem Pair.terminal (hw : A.Pair β t x y) (h : A.Law)
    (hx : A.T 0 x + A.T 1 y = 0) (hy : A.T 0 y - A.T 1 x = 0) :
    β = t*(t+1) := by
  have hx' := eq_neg_of_add_eq_zero_left hx
  have hy' := sub_eq_zero.mp hy
  rcases hw.ne with hx0|hy0
  · apply smul_left_injective ℝ hx0
    change β • x = (t*(t+1)) • x
    rw [← hw.left,casimir,Fin.sum_univ_three,add_assoc]
    rw [hw.square,hx',← hy',map_neg,h.swap 0 1 y]
    change -(-(A.T 0 (A.T 1 y)) + (A.T 0 (A.T 1 y) + A.T 2 y + -(t^2 • x))) = _
    rw [hw.second]
    module
  apply smul_left_injective ℝ hy0
  have hs : A.T 2 (A.T 2 y) = -(t^2 • y) := by simpa only [neg_sq] using hw.swap.square
  change β • y = (t*(t+1)) • y
  rw [← hw.right,casimir,Fin.sum_univ_three,add_assoc]
  rw [hs,hy',eq_neg_of_add_eq_zero_right hx,map_neg,h.swap 0 1 x]
  change -(A.T 0 (A.T 1 x) + (-(A.T 0 (A.T 1 x) + A.T 2 x) + -(t^2 • y))) = _
  rw [hw.first]
  module


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
