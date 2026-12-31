module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Shell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Itemwise order for the two sides of a cut. It preserves separation, lattice units and containment of protected bands. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room

open Metric MeasureTheory
open Volume (Space center dist_center)
open QFTInfra.Foundation (Point radius)
open Critical (Spacing)
open scoped Classical

variable {A B : ℝ} {q s : Sphere} {w : Family} {i j : Item}
    {k : ℕ} {S : Finset Space} {z : Space}
variable {v : Family} {m n : ℕ} {t : Spacing} {x y : Point 2}

structure Ratio (A B : ℝ) : Prop where
  protect : 4 ≤ A
  ratio : A^2 < B

theorem Ratio.one (h : Ratio A B) : 1 ≤ A := by linarith only [h.protect]
theorem Ratio.pos (h : Ratio A B) : 0 < A := zero_lt_one.trans_le h.one
theorem Ratio.large (h : Ratio A B) : 1 < B :=
  (one_le_pow₀ h.one).trans_lt h.ratio
theorem Ratio.base (h : Ratio A B) : 0 < B := zero_lt_one.trans h.large

theorem radial_zero (x : Point 2) : radius (x-x) = 0 := by rw [← dist_center,dist_self]

theorem radial_pos (x y : Point 2) : 0 ≤ radius (x-y) := by rw [← dist_center]; exact dist_nonneg

theorem triangle (x y z : Point 2) : radius (x-z) ≤ radius (x-y)+radius (y-z) := by
  simp only [← dist_center]
  exact dist_triangle _ _ _

theorem hole_bound (h : Ratio A B) (i : Item) :
    i.hole A ≤ A*i.last B :=
  ((i.hole_le h.one).trans (i.first_le h.large.le)).trans
    (le_mul_of_one_le_left (i.last_pos h.large.le).le h.one)

theorem within_concentric (h : Ratio A B) (hij : Within A B i j) :
    i.last B < j.first := by
  have h₁ := le_mul_of_one_le_left (i.last_pos h.large.le).le h.one
  exact (h₁.trans (le_add_of_nonneg_left (radial_pos i.center j.center))).trans_lt
    ((show radius (i.center-j.center) + A * i.last B < j.hole A from hij).trans_le (j.hole_le h.one))

structure Fragment (A B : ℝ) (i j : Item) : Prop where
  same : i.center = j.center
  first : j.first ≤ i.first
  last : i.last B ≤ j.last B
  hole : j.hole A ≤ i.hole A
  unit : ∃ n : ℕ, i.first = j.first * B^n
  plain : i.marks = 0 → i = j
  chain : 0 < i.marks → 0 < j.marks

theorem Fragment.refl (A B : ℝ) (i : Item) : Fragment A B i i :=
  ⟨rfl,le_rfl,le_rfl,le_rfl,⟨0,by rw [pow_zero,mul_one]⟩,fun _ => rfl,id⟩

variable {a b : Item}

theorem Fragment.within (h : Fragment A B i a) (g : Fragment A B j b)
    (hA : 0 ≤ A) (hab : Within A B a b) : Within A B i j := by
  rw [Within,h.same,g.same]
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left h.last hA)).trans_lt
    ((show radius (a.center-b.center) + A * a.last B < b.hole A from hab).trans_le g.hole)

theorem Fragment.free (h : Fragment A B i a) (g : Fragment A B j b)
    (hA : 0 ≤ A) (hab : Free A B a b) : Free A B i j := by
  rcases hab with ha|ha|ha
  · left
    rw [Apart,h.same,g.same]
    exact (add_le_add (mul_le_mul_of_nonneg_left h.last hA)
      (mul_le_mul_of_nonneg_left g.last hA)).trans_lt ha
  · exact Or.inr (Or.inl (h.within g hA ha))
  exact Or.inr (Or.inr (g.within h hA ha))

theorem Fragment.holds (h : Fragment A B i a) (hA : 0 ≤ A) (hi : Room.holds A B i z) :
    Room.holds A B a z := by
  rw [Room.holds,h.same] at hi
  exact ⟨h.hole.trans_lt hi.1,hi.2.trans_le (mul_le_mul_of_nonneg_left h.last hA)⟩

theorem Fragment.thick (h : Fragment A B i a) (ha : Room.thick A q a) :
    Room.thick A q i := by
  rw [Room.thick,h.same]
  unfold Room.thick at ha
  exact ha.trans (max_le_max le_rfl h.first)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
