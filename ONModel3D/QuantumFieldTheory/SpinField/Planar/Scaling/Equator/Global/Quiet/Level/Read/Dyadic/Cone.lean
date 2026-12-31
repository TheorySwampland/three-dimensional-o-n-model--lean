module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Read.Cut.View
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Distinguish the clearance b used only around the tips from the
uniform slope β used to count dyadic cells along the whole circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic

open Metric Set Cut
open scoped Classical

structure Cone {N : Set ℂ} {c : ℂ} {d b : ℝ} {k : ℕ} (g : Chart N c d b k) (β : ℝ) where
  pos : 0 < β
  slope : 1000*β*(1+g.cross.C) ≤ 1
  margin : 1000*β*d ≤ g.cross.margin

namespace Cone

variable {N : Set ℂ} {c x y z : ℂ} {d b s t β : ℝ} {k : ℕ} {g : Chart N c d b k} (u : Cone g β)

def r (_ : Cone g β) (t : ℝ) (x : ℂ) : ℝ := β * g.span t x

include u in
theorem slope_le : 1000*β ≤ 1 := by
  have h := mul_pos u.pos g.cross.pos
  linarith only [u.slope,h]

theorem r_pos (ht : 0 < t) (hs : t ≤ d) (x : ℂ) : 0 < u.r t x :=
  mul_pos u.pos (ht.trans_le (g.span_low hs _))

theorem r_bound (t : ℝ) (x : ℂ) : u.r t x ≤ β*d :=
  mul_le_mul_of_nonneg_left (g.span_le _ _) u.pos.le

include u in
theorem budget : 1000*(β*d) ≤ d := by
  rw [← mul_assoc]
  exact mul_le_of_le_one_left g.size.le u.slope_le

theorem narrow (t : ℝ) (x : ℂ) : 1000*u.r t x ≤ d :=
  (mul_le_mul_of_nonneg_left (u.r_bound _ _) (by norm_num)).trans u.budget

theorem locate (ht : 0 < t) (hx : dist z c ≤ d) :
    ∃ p ∈ g.marks, dist z p ≤ (number k β:ℝ)*u.r t z := by
  have h₁ : 1 ≤ (number k β:ℝ)*β := by
    rw [← div_le_iff₀ u.pos]
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left ..))
  have h₂ : g.span t z ≤ (number k β:ℝ)*u.r t z := by
    rw [r,← mul_assoc]
    exact le_mul_of_one_le_left (le_min g.size.le (add_nonneg ht.le infDist_nonneg)) h₁
  have h₃ : c ∈ g.marks := Finset.mem_insert_self ..
  by_cases hd : d ≤ t + infDist z (g.marks : Set ℂ)
  · exact ⟨c,h₃,hx.trans ((min_eq_left hd).symm.le.trans h₂)⟩
  obtain ⟨p,hp,he⟩ := g.marks.finite_toSet.isCompact.exists_infDist_eq_dist ⟨c,h₃⟩ z
  refine ⟨p,hp,le_trans ?_ h₂⟩
  rw [Chart.span,min_eq_right (le_of_not_ge hd),he]
  exact le_add_of_nonneg_left ht.le

variable {l : ℕ} {P Q B : Set ℂ}

def strip (ht : 0 < t) (hs : t ≤ d) (hl : 22*d < 2^l*t)
    (hb : ball c (2*d) ⊆ B) (hp : P ⊆ closedBall c d)
    (hg : ∀ x ∈ P, ∀ y ∈ Q, 22*u.r t x ≤ dist x y) : Width.Strip (number k β) l P Q B where
  δ := β*t
  K := ‖c‖+d
  r := u.r t
  centres := g.marks
  pos := mul_pos u.pos ht
  count := (Finset.card_insert_le _ _).trans
    ((Nat.add_le_add_right g.count 1).trans (Nat.le_add_right ..))
  bounded x hx := by
    have hd := mem_closedBall.mp (hp hx)
    have he := dist_triangle x c 0
    rw [dist_zero_right,dist_zero_right] at he
    linarith only [hd,he]
  low x _ := mul_le_mul_of_nonneg_left (g.span_low hs _) u.pos.le
  high x _ := by
    linarith only [u.r_bound t x,mul_lt_mul_of_pos_left hl u.pos]
  locate _ hx := u.locate ht (mem_closedBall.mp (hp hx))
  apart := hg
  room x hx y hy := hb (mem_ball.mpr (by
    linarith only [u.narrow t x,g.size,dist_triangle y x c,hy,mem_closedBall.mp (hp hx)]))

def belt (t : ℝ) := {x | |dist x c - g.cross.radius| ≤ 22*u.r t x}

theorem transversal (hx : x ∈ u.belt t) (hz : z ∈ frontier (N ∩ ball c d))
    (h : dist x z ≤ 23*u.r t x) :
    ∃ p ∈ g.cross.points, dist x p ≤ (23+45*g.cross.C) * u.r t x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp (show |dist x c - g.cross.radius| ≤ _ from hx)
  have hr : |dist z c - g.cross.radius| ≤ 45*u.r t x := by
    have he := dist_triangle z x c
    rw [dist_comm z x] at he
    exact abs_le.mpr ⟨by linarith only [h₁,h,dist_triangle x z c],
      by linarith only [h₂,h,he]⟩
  have hz' : z ∈ frontier N := by
    rcases frontier_inter_subset _ _ hz with hN|hB
    · exact hN.1
    have he := mem_sphere.mp (frontier_ball_subset_sphere hB.2)
    exfalso
    linarith only [g.size,g.cross.mid.2,he,(abs_le.mp hr).2,u.narrow t x]
  have hm : |dist z c - g.cross.radius| < g.cross.margin := by
    linarith only [g.cross.thin.1,u.margin,u.r_bound t x,hr]
  obtain ⟨p,hp,hd⟩ := g.cross.near z hz' hm
  exact ⟨p,hp,by linarith only [h,dist_triangle x z p,hd,
    mul_le_mul_of_nonneg_left hr g.cross.pos.le]⟩

theorem mid_gap (ht : 0 < t) (hd : t ≤ d) (hs : 0 < s) (hu : s ≤ β*t)
    (hN : x ∈ bed N c d s) (hx : x ∈ u.belt t) (he : x ∉ g.heads (2*t))
    (hy : y ∉ bed N c d s) : 22*u.r t x ≤ dist x y := by
  by_contra! hw
  have hl : s ≤ u.r t x := hu.trans (mul_le_mul_of_nonneg_left (g.span_low hd _) u.pos.le)
  obtain ⟨z,hz,h⟩ := bed_edge g.opened hs.le hN hy
  obtain ⟨p,hp,hh⟩ := u.transversal hx hz (by linarith only [h,hl,hw])
  apply he
  refine ⟨p,hp,?_⟩
  have h₁ : 0 < g.span t x := ht.trans_le (g.span_low hd _)
  have h₂ := mul_le_mul_of_nonneg_right u.slope h₁.le
  have h₃ := mul_pos g.cross.pos (u.r_pos ht hd x)
  unfold r at hh h₃
  linarith only [ht,hh,h₂,h₃,mul_pos u.pos h₁,g.span_near t x hp]

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Dyadic
end
