module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Layer.Interior
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Gauge

/-! Ordered magnetic rows in the current free state. Reversing a
horizontal edge uses only the even two-point function of that row. -/

public section
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return (Active)

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open NonGaussian
open Free (Dose edge)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} (h : Ordered ν f A B m T η)
    (hν : Active ν) {j : K} {i : Site} (hi : f j i ≠ 0)
include h hν hi

private theorem across_active {k : K} (hne : j ≠ k) {C D : ℝ} (hD : 0 ≤ D)
    (he : ∀ z : ℝ, z ≤ A * B k → z ≤ A * B j → z * C ≤ A * B k * D) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * C) ≤ m k * D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h.total k) hD)
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun x hx => ?_
  have hx' := Finsupp.mem_support_iff.mp hx
  have hk := h.apart j k hne i x hi hx'
  have hj := h.apart k j hne.symm x i hx' hi
  have hs : edge ν x i = edge ν i x := by
    rw [edge,edge,← neg_sub i x,hν.twoPoint_neg]
  rw [hs] at hj
  have hp (l : K) := mul_pos h.ha (h.hb l)
  have hb := he (edge ν i x) (by linarith only [hk,hp k]) (by linarith only [hj,hp j])
  rw [mul_right_comm (edge ν i x),mul_comm _ (f k x),mul_assoc (f k x),mul_assoc (f k x)]
  exact mul_le_mul_of_nonneg_left hb (h.pos k x)

theorem ordinary_left_all_active (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * A) ≤ m k * A := by
  rcases eq_or_ne j k with rfl|hne
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row _ _ hi) h.ha.le
  exact h.across_active hν hi hne h.ha.le fun _ hz _ => mul_le_mul_of_nonneg_right hz h.ha.le

theorem ordinary_right_all_active (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * B k) ≤ m k * B j := by
  rcases eq_or_ne j k with rfl|hne
  · rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row _ _ hi) (h.hb _).le
  exact h.across_active hν hi hne (h.hb j).le fun _ _ hz =>
    (mul_le_mul_of_nonneg_right hz (h.hb k).le).trans_eq (mul_right_comm _ _ _)

theorem ordinary_left_active (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * A) ≤
      ((if j ≤ k then 1 else η) * m k) * A := by
  rcases le_or_gt j k with hj|hj
  · rw [ite_eq_left hj,one_mul]
    exact h.ordinary_left_all_active hν hi k
  rw [ite_eq_right (not_le.mpr hj),mul_comm η, mul_assoc]
  refine h.across_active hν hi hj.ne' (mul_nonneg h.leak h.ha.le) fun z _ hz => ?_
  have hb := hz.trans (mul_le_mul_of_nonneg_left (h.order k j hj) h.ha.le)
  exact (mul_le_mul_of_nonneg_right hb h.ha.le).trans_eq (by ring)

theorem ordinary_right_active (k : K) :
    (∑ x ∈ (f k).support, edge ν i x * f k x * B k) ≤
      ((if k ≤ j then 1 else η) * m k) * B j := by
  rcases le_or_gt k j with hk|hk
  · rw [ite_eq_left hk,one_mul]
    exact h.ordinary_right_all_active hν hi k
  rw [ite_eq_right (not_le.mpr hk),mul_comm η, mul_assoc]
  exact h.across_active hν hi hk.ne (mul_nonneg h.leak (h.hb j).le) fun _ hz _ =>
    mul_le_mul hz (h.order j k hk) (h.hb k).le (mul_pos h.ha (h.hb k)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open Free (Dose edge)
open Shell (boost boost_le one_le_boost sum_boost_le)
open NonGaussian

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ}

theorem interior_active (h : Ordered ν f A B m T η) (hν : Active ν)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Interior ν f (upper f A m a) (lower f B m b) (rate T m) := by
  have both (i : Site) (hi : Layer.total f Finset.univ i ≠ 0)
      (c : Site → ℝ) (hc : c ∈ ({upper f A m a, lower f B m b} : Set (Site → ℝ))) :
      Rows ν f c (rate T m) i := by
    obtain ⟨j, _, hj⟩ := (total_ne h.pos Finset.univ i).mp hi
    rcases Set.mem_insert_iff.mp hc with rfl | hlow
    · exact rows hj h.hm h.small h.bound h.leak h.tiny (fun _ => A) _ h.ha.le
        (fun hx => h.upper_eq a hx) (h.ordinary_left_active hν hj) (h.ordinary_left_all_active hν hj)
    obtain rfl := Set.mem_singleton_iff.mp hlow
    exact rows (K := Kᵒᵈ) hj h.hm h.small h.bound h.leak h.tiny B _ (h.hb j).le
      (fun hx => h.lower_eq b hx) (h.ordinary_right_active hν hj) (h.ordinary_right_all_active hν hj)
  exact ⟨h.pos, h.upper_pos ha, h.lower_pos hb, h.rate_nonneg, h.patch_total a b,
    fun i hi c hc => (both i hi c hc).1, fun i hi c hc => (both i hi c hc).2,
    h.disjoint, h.patch_apart a b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered
