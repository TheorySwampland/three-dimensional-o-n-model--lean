module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Order
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Total
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordinary
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Patch.Unit

/-! Sum each weighted row one ring at a time. The order dual gives the
negative endpoint estimate from the same scalar product inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered

open Free (Dose edge)
open Shell (boost boost_le one_le_boost sum_boost_le)
open NonGaussian

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ}

private def Rows (ν : State) (f : K → Dose) (c : Site → ℝ) (u : K → ℝ) (i : Site) : Prop :=
  (∑ x ∈ (Layer.total f Finset.univ).support, edge ν i x * Layer.total f Finset.univ x * c x ≤
    1/2 * c i) ∧
  ∀ k, ∑ x ∈ (f k).support, edge ν i x * f k x * c x ≤ u k * c i

private theorem rows {j : K} {i : Site} (hi : f j i ≠ 0)
    (hm : 0 ≤ m) (hs : ∀ k, m k ≤ 1/8) (hT : ∑ k, m k ≤ T)
    (hη : 0 ≤ η) (he : η * T * Real.exp (8*T) ≤ 1/4)
    (C : K → ℝ) (c : Site → ℝ) (hj : 0 ≤ C j)
    (hc : ∀ {k x}, f k x ≠ 0 → c x = C k * boost m k)
    (hpart : ∀ k, ∑ x ∈ (f k).support, edge ν i x * f k x * C k ≤
      ((if j ≤ k then 1 else η) * m k) * C j)
    (hall : ∀ k, ∑ x ∈ (f k).support, edge ν i x * f k x * C k ≤ m k * C j) :
    Rows ν f c (rate T m) i := by
  have eq (k : K) :
      (∑ x ∈ (f k).support, edge ν i x * f k x * c x) =
        (∑ x ∈ (f k).support, edge ν i x * f k x * C k) * boost m k := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x hx => by rw [hc (Finsupp.mem_support_iff.mp hx), ← mul_assoc]
  have hp (k : K) := zero_le_one.trans (one_le_boost hm k)
  constructor
  · rw [sum_total_row, hc hi]
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (sum_boost_le hm hs hT hη he j) hj).trans_eq ?_)
    · rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [eq, mul_right_comm _ (boost m k)]
      exact mul_le_mul_of_nonneg_right (hpart k) (hp k)
    · ac_rfl
  intro k
  have hu : boost m k ≤ Real.exp (8*T) ^ 2 * boost m j := by
    have hu := boost_le hm hT k
    refine hu.trans (le_trans ?_ (le_mul_of_one_le_right (sq_nonneg _) (one_le_boost hm j)))
    rw [sq]
    exact le_mul_of_one_le_right (Real.exp_pos _).le ((one_le_boost hm k).trans hu)
  rw [eq, rate, hc hi]
  exact (mul_le_mul_of_nonneg_right (hall k) (hp k)).trans
    ((mul_le_mul_of_nonneg_left hu (mul_nonneg (hm k) hj)).trans_eq (by ac_rfl))

theorem interior (h : Ordered ν f A B m T η) (hν : IsFreeBoundaryState betaChi ν)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    Interior ν f (upper f A m a) (lower f B m b) (rate T m) := by
  have both (i : Site) (hi : Layer.total f Finset.univ i ≠ 0)
      (c : Site → ℝ) (hc : c ∈ ({upper f A m a, lower f B m b} : Set (Site → ℝ))) :
      Rows ν f c (rate T m) i := by
    obtain ⟨j, _, hj⟩ := (total_ne h.pos Finset.univ i).mp hi
    rcases Set.mem_insert_iff.mp hc with rfl | hlow
    · exact rows hj h.hm h.small h.bound h.leak h.tiny (fun _ => A) _ h.ha.le
        (fun hx => h.upper_eq a hx) (h.ordinary_left hν hj) (h.ordinary_left_all hν hj)
    obtain rfl := Set.mem_singleton_iff.mp hlow
    exact rows (K := Kᵒᵈ) hj h.hm h.small h.bound h.leak h.tiny B _ (h.hb j).le
      (fun hx => h.lower_eq b hx) (h.ordinary_right hν hj) (h.ordinary_right_all hν hj)
  exact ⟨h.pos, h.upper_pos ha, h.lower_pos hb, h.rate_nonneg, h.patch_total a b,
    fun i hi c hc => (both i hi c hc).1, fun i hi c hc => (both i hi c hc).2,
    h.disjoint, h.patch_apart a b⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Ordered
