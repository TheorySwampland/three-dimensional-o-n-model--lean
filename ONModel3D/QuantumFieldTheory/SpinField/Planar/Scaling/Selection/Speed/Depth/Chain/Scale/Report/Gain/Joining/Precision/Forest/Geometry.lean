module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Forest.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The reading radius of a branch dominates its inner hole.
Its doubled ball still fits in the protection radius used to
separate siblings. This also bounds every active thickening in
the gap integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest

open MeasureTheory Set

open Network Network.Diagram Network.Diagram.Forest
open QFTInfra.Foundation (Point radius)
open Finset (univ mem_univ)
open scoped Classical

variable {s : Shape} {A B L : ℝ} {x : Data s} {i j : Branch s}

def cap (B L : ℝ) (x : Data s) (i : Branch s) := L * size B x (last i)

def room (B L : ℝ) (x : Data s) (i : Branch s) : Set Volume.Space :=
  Metric.ball (Volume.center (center x (first i))) (2*cap B L x i)

def locations (A B : ℝ) (x : Data s) (i : Branch s) :
    ↥(subtree A B x univ i) → Point 2 := fun j => center x (first j.val)

def scales (A B : ℝ) (x : Data s) (i : Branch s) :
    ↥(subtree A B x univ i) → ℝ := fun j => size B x (first j.val)

def charge (A B L : ℝ) (x : Data s) (i : Branch s) :=
  Volume.omega (locations A B x i) (scales A B x i) (cap B L x i)

theorem siblings (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B) (hL : 2*L ≤ A)
    (p : Option (Branch s)) :
    (children A B x univ p : Set (Branch s)).PairwiseDisjoint (room B L x) := by
  intro i hi j hj hne
  apply Metric.ball_disjoint_ball
  rw [Volume.dist_center,cap,cap,← mul_assoc,← mul_assoc]
  exact (sibling_margin h hA hB hi hj hne hL hL).le

theorem hole_le (hA : 1 < A) (hB : A^2 < B) (hL : 1 ≤ L) (x : Data s) (i : Branch s) :
    innerRadius A B x i ≤ cap B L x i := by
  have h₁ : 1 ≤ B := (one_le_pow₀ hA.le).trans hB.le
  have h₂ := positive (zero_lt_one.trans_le h₁) x (last i)
  refine le_trans ?_ (le_mul_of_one_le_left h₂.le hL)
  cases i with
  | inl i => exact h₂.le
  | inr i =>
    change ((x.2 i).2.val * B ^ 0) / A ≤ (x.2 i).2.val * B ^ (s.2.2 i)
    rw [pow_zero,mul_one]
    exact (div_le_self (x.2 i).2.property.le hA.le).trans
      (le_mul_of_one_le_right (x.2 i).2.property.le (one_le_pow₀ h₁))

theorem smaller (hA : 1 < A) (hB : A^2 < B) (hL : 1 ≤ L)
    (h : BranchInside A B x j i) (hL' : L ≤ A) : cap B L x j ≤ cap B L x i := by
  have hb : 0 < B := (sq_nonneg A).trans_lt hB
  have h₀ : 0 ≤ radius (center x (first j)-center x (first i)) := Real.sqrt_nonneg _
  exact (mul_le_mul_of_nonneg_right hL' (positive hb x (last j)).le).trans
    ((le_add_of_nonneg_left h₀).trans ((le_of_lt h).trans (hole_le hA hB hL x i)))

theorem balls_room (hA : 1 < A) (hB : A^2 < B) (hL : 1 ≤ L) (x : Data s) (i : Branch s) :
    Volume.balls (locations A B x i) (scales A B x i) (cap B L x i) ⊆ room B L x i := by
  intro p hp
  obtain ⟨⟨j,hj⟩,_,hj'⟩ := mem_iUnion.mp hp
  have hc : dist (Volume.center (center x (first j))) (Volume.center (center x (first i))) ≤
      cap B L x i := by
    rcases (mem_subtree.mp hj).2 with rfl|h
    · rw [dist_self]
      exact (cover_radii hA hB x _).1.trans (hole_le hA hB hL x _)
    rw [Volume.dist_center]
    have ho := (cover_radii hA hB x j).1.trans (cover_radii hA hB x j).2.le
    exact (le_add_of_nonneg_right ho).trans ((le_of_lt h).trans (hole_le hA hB hL x i))
  apply Metric.mem_ball.mpr
  rw [two_mul]
  exact (dist_triangle _ _ _).trans_lt (add_lt_add_of_lt_of_le (Metric.mem_ball.mp hj') hc)

theorem children_charge (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hL : 1 ≤ L) (hL' : 2*L ≤ A) (i : Branch s) :
    ∑ j ∈ children A B x univ (some i), charge A B L x j ≤ charge A B L x i := by
  have hb : 0 < B := (sq_nonneg A).trans_lt hB
  unfold charge
  refine omega_many (fun _ => positive hb x _) (fun _ _ _ => positive hb x _) ?_
    ((siblings h hA hB hL' (some i)).mono_on (fun j _ => balls_room hA hB hL x j)) ?_
  · intro j hj k
    exact ⟨⟨k.val,subtree_mono hA hB (child_inside hj) k.property⟩,rfl,le_rfl⟩
  · exact fun _ hj => smaller hA hB hL (child_inside hj) (by linarith only [hL,hL'])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Forest
end
