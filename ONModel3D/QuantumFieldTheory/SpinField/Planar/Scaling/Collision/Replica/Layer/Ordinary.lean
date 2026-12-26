module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Order
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! Ordinary rows between ordered rings, before changing the weights.
For a step against the order the two orientations of the edge give
the smaller of the two endpoint costs. The uniform estimates below
do not require the loss parameter to be at most one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open NonGaussian
open Free (Dose edge)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} (h : Ordered ν f A B m T η)
    (hν : IsFreeBoundaryState betaChi ν) {j : K} {i : Site} (hi : f j i ≠ 0)
include h hν hi

private theorem across {k : K} (hne : j ≠ k) {C D : ℝ} (hD : 0 ≤ D)
    (he : ∀ z : ℝ, z ≤ A * B k → z ≤ A * B j → z * C ≤ A * B k * D) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * C) ≤ m k * D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.total k) hD)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := Finsupp.mem_support_iff.mp hx
  have hk := h.apart j k hne i x hi hx'
  have hj := h.apart k j hne.symm x i hx' hi
  have hs : edge ν x i = edge ν i x := by
    rw [edge,edge,← neg_sub i x,Threshold.twoPoint_neg hν]
  rw [hs] at hj
  have hp (l : K) := mul_pos h.ha (h.hb l)
  have hb := he (edge ν i x) (by linarith only [hk,hp k]) (by linarith only [hj,hp j])
  rw [mul_right_comm (edge ν i x),mul_comm _ (f k x),mul_assoc (f k x),mul_assoc (f k x)]
  exact mul_le_mul_of_nonneg_left hb (h.pos k x)

theorem ordinary_left_all (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * A) ≤ m k * A := by
  rcases eq_or_ne j k with rfl|hne
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row _ _ hi) h.ha.le
  exact h.across hν hi hne h.ha.le fun _ hz _ => mul_le_mul_of_nonneg_right hz h.ha.le

theorem ordinary_right_all (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * B k) ≤ m k * B j := by
  rcases eq_or_ne j k with rfl|hne
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row _ _ hi) (h.hb _).le
  exact h.across hν hi hne (h.hb j).le fun _ _ hz =>
    (mul_le_mul_of_nonneg_right hz (h.hb k).le).trans_eq (mul_right_comm _ _ _)

theorem ordinary_left (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * A) ≤
      ((if j ≤ k then 1 else η) * m k) * A := by
  rcases le_or_gt j k with hj|hj
  · rw [ite_eq_left hj,one_mul]
    exact h.ordinary_left_all hν hi k
  rw [ite_eq_right (not_le.mpr hj),mul_comm η, mul_assoc]
  refine h.across hν hi hj.ne' (mul_nonneg h.leak h.ha.le) fun z _ hz => ?_
  have hb := hz.trans (mul_le_mul_of_nonneg_left (h.order k j hj) h.ha.le)
  exact (mul_le_mul_of_nonneg_right hb h.ha.le).trans_eq (by ring)

theorem ordinary_right (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * B k) ≤
      ((if k ≤ j then 1 else η) * m k) * B j := by
  rcases le_or_gt k j with hk|hk
  · rw [ite_eq_left hk,one_mul]
    exact h.ordinary_right_all hν hi k
  rw [ite_eq_right (not_le.mpr hk),mul_comm η, mul_assoc]
  exact h.across hν hi hk.ne (mul_nonneg h.leak (h.hb j).le) fun _ hz _ =>
    mul_le_mul hz (h.order j k hk) (h.hb k).le (mul_pos h.ha (h.hb k)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered
