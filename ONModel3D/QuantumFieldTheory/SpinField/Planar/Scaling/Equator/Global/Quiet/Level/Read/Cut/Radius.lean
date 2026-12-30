module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! One profile serves all three separated readings. Its
lower scale is the cutoff and its upper scale is fixed by
the radius of the frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut.Chart

open Set Metric
open scoped Classical

variable {N : Set ℂ} {c z : ℂ} {d b t : ℝ} {k : ℕ} (g : Chart N c d b k)

def marks : Finset ℂ := insert c g.cross.points

def span (t : ℝ) (x : ℂ) : ℝ := min d (t + infDist x (g.marks : Set ℂ))

def r (t : ℝ) (x : ℂ) : ℝ := b * g.span t x

def heads (t : ℝ) := {x : ℂ | ∃ p ∈ g.cross.points, dist x p < t}

include g in
theorem size : 0 < d := by linarith only [g.cross.thin.1,g.cross.thin.2]

include g in
theorem slope_le : 1000*b ≤ 1 := by
  have h := mul_pos g.pos g.cross.pos
  linarith only [g.slope,h]

theorem span_le (t : ℝ) (x : ℂ) : g.span t x ≤ d := min_le_left ..

theorem span_low (ht : t ≤ d) (x : ℂ) : t ≤ g.span t x :=
  le_min ht (le_add_of_nonneg_right infDist_nonneg)

theorem span_near (t : ℝ) (x : ℂ) (hz : z ∈ g.cross.points) :
    g.span t x ≤ t + dist x z :=
  (min_le_right ..).trans (add_le_add le_rfl
    (infDist_le_dist_of_mem (show z ∈ (g.marks : Set ℂ) from Finset.mem_insert_of_mem hz)))

theorem span_head {a : ℝ} (h : z ∈ g.heads a) : g.span t z < t + a := by
  obtain ⟨p,hp,hz⟩ := h
  exact (g.span_near t z hp).trans_lt (add_lt_add_right hz _)

theorem r_pos (ht : 0 < t) (hs : t ≤ d) (x : ℂ) : 0 < g.r t x :=
  mul_pos g.pos (ht.trans_le (g.span_low hs _))

theorem r_bound (t : ℝ) (x : ℂ) : g.r t x ≤ b*d :=
  mul_le_mul_of_nonneg_left (g.span_le _ _) g.pos.le

include g in
theorem budget : 1000*(b*d) ≤ d := by
  rw [← mul_assoc]
  exact mul_le_of_le_one_left g.size.le g.slope_le

theorem narrow (t : ℝ) (x : ℂ) : 1000*g.r t x ≤ d :=
  (mul_le_mul_of_nonneg_left (g.r_bound _ _) (by norm_num)).trans g.budget

theorem locate (ht : 0 < t) (hx : dist z c ≤ d) :
    ∃ p ∈ g.marks, dist z p ≤ (number k b:ℝ)*g.r t z := by
  have h₁ : 1 ≤ (number k b:ℝ)*b := by
    rw [← div_le_iff₀ g.pos]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have h₂ : g.span t z ≤ (number k b:ℝ)*g.r t z := by
    rw [r,← mul_assoc]
    exact le_mul_of_one_le_left (le_min g.size.le (add_nonneg ht.le infDist_nonneg)) h₁
  have h₃ : c ∈ g.marks := Finset.mem_insert_self ..
  by_cases hd : d ≤ t + infDist z (g.marks : Set ℂ)
  · exact ⟨c,h₃,hx.trans ((min_eq_left hd).symm.le.trans h₂)⟩
  obtain ⟨p,hp,he⟩ := g.marks.finite_toSet.isCompact.exists_infDist_eq_dist ⟨c,h₃⟩ z
  refine ⟨p,hp,le_trans ?_ h₂⟩
  rw [span,min_eq_right (le_of_not_ge hd),he]
  exact le_add_of_nonneg_left ht.le

variable {l : ℕ} {P Q B : Set ℂ}

def strip (ht : 0 < t) (hs : t ≤ d) (hl : 22*d < 2^l*t)
    (hb : ball c (2*d) ⊆ B) (hp : P ⊆ closedBall c d)
    (hg : ∀ x ∈ P, ∀ y ∈ Q, 22*g.r t x ≤ dist x y) : Width.Strip (number k b) l P Q B where
  δ := b*t
  K := ‖c‖+d
  r := g.r t
  centres := g.marks
  pos := mul_pos g.pos ht
  count := (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right g.count 1).trans (Nat.le_add_right ..))
  bounded x hx := by
    have hd := mem_closedBall.mp (hp hx)
    have he := dist_triangle x c 0
    rw [dist_zero_right,dist_zero_right] at he
    linarith only [hd,he]
  low x _ := mul_le_mul_of_nonneg_left (g.span_low hs _) g.pos.le
  high x _ := by
    linarith only [g.r_bound t x,mul_lt_mul_of_pos_left hl g.pos]
  locate _ hx := g.locate ht (mem_closedBall.mp (hp hx))
  apart := hg
  room x hx y hy := hb (mem_ball.mpr (by
    linarith only [g.narrow t x,g.size,dist_triangle y x c,hy,mem_closedBall.mp (hp hx)]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Cut.Chart
end
