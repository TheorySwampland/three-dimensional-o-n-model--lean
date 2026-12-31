module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Anchor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room.Grid
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The interior of a protected band has a witness in a fixed finite grid. Extending each band down to the preceding one leaves no internal gap. -/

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

def holds (A B : ℝ) (i : Item) (z : Space) : Prop :=
  i.hole A < dist z (center i.center) ∧ dist z (center i.center) < A*i.last B

theorem holds_separate (h : Free A B i j) (hi : holds A B i z) (hj : holds A B j z) :
    False := by
  rcases h with h|h|h
  · rw [Apart,← dist_center] at h
    have ht := dist_triangle_left (center i.center) (center j.center) z
    linarith only [h,hi.2,hj.2,ht,dist_comm (center i.center) z,dist_comm (center j.center) z]
  · rw [Within,← dist_center] at h
    linarith only [h,hi.2,hj.1,dist_triangle z (center i.center) (center j.center)]
  rw [Within,← dist_center] at h
  linarith only [h,hj.2,hi.1,dist_triangle z (center j.center) (center i.center)]

def sample (q : Sphere) (v : Space) : Space := center q.1 + q.2.val • v

def thick (A : ℝ) (q : Sphere) (i : Item) : Prop :=
  16*A*q.2.val ≤ max (radius (q.1-i.center)) i.first

theorem meet_large (hA : 4 ≤ A) (_hR : 0 < s.2.val)
    (h : 16*A*q.2.val ≤ max (radius (q.1-s.1)) s.2.val)
    (hm : radius (q.1-s.1) - q.2.val ≤ A*s.2.val) :
    8*q.2.val ≤ s.2.val := by
  have hu := mul_le_mul_of_nonneg_right hA q.2.property.le
  have hq : 0 < q.2.val := q.2.property
  rcases le_max_iff.mp h with h|h
  · apply le_of_mul_le_mul_left _ (by linarith only [hA] : 0 < A)
    linarith only [hu,h,hm,hq]
  linarith only [h,hu,hq]

theorem edge_bounds (hA : 4 ≤ A) (hB : A^2 < B) (k : ℕ) {R : ℝ} (hr : 0 < R) :
    0 ≤ edge A B k R ∧ edge A B k R ≤ R/A := by
  have hp : 0 < A := by linarith only [hA]
  have hb : 0 < B := (sq_nonneg A).trans_lt hB
  unfold edge
  split
  · exact ⟨by positivity,le_rfl⟩
  refine ⟨by positivity,?_⟩
  rw [← mul_div_assoc,div_le_div_iff₀ hb hp]
  linarith only [mul_le_mul_of_nonneg_right hB.le hr.le]

theorem MeetsBand.hit (h : MeetsBand A B k s q) (hA : 4 ≤ A) (hB : A^2 < B)
    (hS : Covers S) (ht : 16*A*q.2.val ≤ max (radius (q.1-s.1)) s.2.val) :
    ∃ v ∈ S, edge A B k s.2.val < dist (sample q v) (center s.1) ∧
      dist (sample q v) (center s.1) < A*s.2.val := by
  have he := meet_large hA s.2.property ht h.2
  obtain ⟨hl,hu⟩ := edge_bounds hA hB k s.2.property
  have hr : 0 < s.2.val := s.2.property
  have htop : edge A B k s.2.val ≤ s.2.val :=
    hu.trans (div_le_self hr.le (by linarith only [hA]))
  refine hS.hit q.2.property hl ?_ (by rw [dist_center]; exact h.1) (by rw [dist_center]; exact h.2)
  linarith only [he,htop,mul_le_mul_of_nonneg_right hA hr.le,hr]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Room
end
