module

public import Mathlib.RingTheory.PowerSeries.Inverse

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction

/-! A deterministic cutoff estimate for four conditional rows.
Only the exact rows require moments. Errors of the approximate
rows enter linearly, even on a record of arbitrarily small mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey

open WordJet (Direction sub_add_bound)

structure Four where
  a : Direction
  g : Direction
  z : Direction
  h : Direction

namespace Four

variable (P : RingSeminorm Direction) (x y : Four)

def det := x.a * x.g - x.z * x.h

def residual := x.z⁻¹ * x.det

def cost := 1 + P x.a + P x.g + P x.z + P x.h + P x.z⁻¹ + P x.residual

def changeSize :=
  (P (x.a-y.a) + P (x.g-y.g)) + (P (x.z-y.z) + P (x.h-y.h))

theorem change_nonneg : 0 ≤ changeSize P x y :=
  add_nonneg (add_nonneg (apply_nonneg ..) (apply_nonneg ..))
    (add_nonneg (apply_nonneg ..) (apply_nonneg ..))

private theorem pair {t : ℝ} {a b c d : Direction} (ha : 1 + P a ≤ t)
    (hb : P b ≤ t) (he : P (a-c) ≤ 1) :
    P (a*b-c*d) ≤ t * (P (a-c)+P (b-d)) := by
  have hc : P c ≤ t := by
    refine (sub_add_bound P c a).trans (le_trans ?_ ha)
    rw [← neg_sub,map_neg_eq_map]
    exact add_le_add he le_rfl
  rw [show a*b-c*d = (a-c)*b+c*(b-d) by ring,mul_add]
  refine (map_add_le_add ..).trans (add_le_add ((map_mul_le_mul ..).trans ?_)
    ((map_mul_le_mul ..).trans ?_))
  · rw [mul_comm t]
    exact mul_le_mul_of_nonneg_left hb (apply_nonneg ..)
  exact mul_le_mul_of_nonneg_right hc (apply_nonneg ..)

theorem bounded {t : ℝ} (hc : cost P x ≤ t) (he : changeSize P x y ≤ 1) :
    P (x.det-y.det) ≤ t * changeSize P x y := by
  unfold cost at hc
  have hn := apply_nonneg P x.a
  have hm := apply_nonneg P x.g
  have h₀ := apply_nonneg P x.z
  have h₁ := apply_nonneg P x.h
  have h₂ := apply_nonneg P x.z⁻¹
  have h₃ := apply_nonneg P x.residual
  unfold changeSize at he
  unfold det changeSize
  rw [show x.a*x.g-x.z*x.h-(y.a*y.g-y.z*y.h) =
    (x.a*x.g-y.a*y.g)-(x.z*x.h-y.z*y.h) by ring,mul_add]
  refine (map_sub_le_add ..).trans (add_le_add
    (pair P (by linarith) (by linarith) ?_) (pair P (by linarith) (by linarith) ?_))
  · linarith only [he,apply_nonneg P (x.g-y.g),apply_nonneg P (x.z-y.z),apply_nonneg P (x.h-y.h)]
  linarith only [he,apply_nonneg P (x.a-y.a),apply_nonneg P (x.g-y.g),apply_nonneg P (x.h-y.h)]

theorem cutoff {t : ℝ} (ht : 1 ≤ t) :
    P x.residual ≤ t^2 * (changeSize P x y + P y.det) + t⁻¹ * cost P x ^ 2 := by
  have ht₀ := zero_lt_one.trans_le ht
  have h₀ := change_nonneg P x y
  have h₁ := apply_nonneg P y.det
  have h₂ : P x.residual ≤ cost P x := le_add_of_nonneg_left (by
    repeat' first | apply add_nonneg | apply apply_nonneg | apply zero_le_one)
  have h₃ : P x.z⁻¹ ≤ cost P x := le_add_of_le_of_nonneg
    (le_add_of_nonneg_left (by repeat' first | apply add_nonneg | apply apply_nonneg | apply zero_le_one))
    (apply_nonneg ..)
  by_cases hc : cost P x ≤ t
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    by_cases he : changeSize P x y ≤ 1
    · rw [sq,mul_assoc]
      refine (map_mul_le_mul P x.z⁻¹ x.det).trans (mul_le_mul (h₃.trans hc) ?_
        (apply_nonneg ..) ht₀.le)
      rw [mul_add]
      exact (sub_add_bound ..).trans (add_le_add (bounded P x y hc he)
        (le_mul_of_one_le_left h₁ ht))
    exact (h₂.trans hc).trans ((le_self_pow₀ ht (by decide : 2 ≠ 0)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_le_of_nonneg (le_of_not_ge he) h₁)))
  refine le_add_of_nonneg_of_le (by positivity) (h₂.trans ?_)
  rw [le_inv_mul_iff₀ ht₀,sq]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge hc) ((apply_nonneg ..).trans h₂)

end Four

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey
end
