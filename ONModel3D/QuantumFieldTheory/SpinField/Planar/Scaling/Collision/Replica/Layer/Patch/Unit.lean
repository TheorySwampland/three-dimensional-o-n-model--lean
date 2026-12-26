module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer.Order

/-! The two endpoint units use the same disjoint shells and opposite
orders of the boosting factors. A site off the shells keeps its own
prescribed unit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer

open Free (Dose edge)
open Shell (boost one_le_boost boost_le)

variable {K : Type} [Fintype K] [LinearOrder K] {ν : State} {f : K → Dose}
    {A T η : ℝ} {B m : K → ℝ} {a b : Site → ℝ} {j : K} {x : Site}

omit [LinearOrder K] in
theorem patch_outside (c : K → ℝ) (a : Site → ℝ) (hx : ∀ k, f k x = 0) :
    patch f c a x = a x := by
  rw [patch,dite_eq_right]
  exact fun ⟨k,hk⟩ => hk (hx k)

omit [LinearOrder K] in
theorem patch_pos {c : K → ℝ} (f : K → Dose) (hc : ∀ j, 0 < c j)
    (ha : ∀ x, 0 < a x) (x : Site) : 0 < patch f c a x := by
  unfold patch
  split
  · exact hc _
  · exact ha _

namespace Ordered

variable (h : Ordered ν f A B m T η)
include h

theorem patch_eq (c : K → ℝ) (a : Site → ℝ) (hx : f j x ≠ 0) :
    patch f c a x = c j := by
  have he : ∃ k, f k x ≠ 0 := ⟨j,hx⟩
  rw [patch,dite_eq_left he]
  exact congrArg c (by_contra fun hkj => hx (h.disjoint _ _ hkj x he.choose_spec))

theorem upper_eq (a : Site → ℝ) (hx : f j x ≠ 0) :
    upper f A m a x = A * boost m j := h.patch_eq _ a hx

theorem lower_eq (b : Site → ℝ) (hx : f j x ≠ 0) :
    lower f B m b x = B j * boost (K := Kᵒᵈ) m j := h.patch_eq _ b hx

theorem upper_pos (ha : ∀ i, 0 < a i) (x : Site) : 0 < upper f A m a x :=
  patch_pos f (fun k => mul_pos h.ha (zero_lt_one.trans_le (one_le_boost h.hm k))) ha x

theorem lower_pos (hb : ∀ i, 0 < b i) (x : Site) : 0 < lower f B m b x :=
  patch_pos f (fun k => mul_pos (h.hb k)
    (zero_lt_one.trans_le (one_le_boost (K := Kᵒᵈ) h.hm k))) hb x

theorem le_upper (a : Site → ℝ) (hx : f j x ≠ 0) : A ≤ upper f A m a x := by
  rw [h.upper_eq a hx]
  exact le_mul_of_one_le_right h.ha.le (one_le_boost h.hm j)

theorem le_lower (b : Site → ℝ) (hx : f j x ≠ 0) : B j ≤ lower f B m b x := by
  rw [h.lower_eq b hx]
  exact le_mul_of_one_le_right (h.hb j).le (one_le_boost (K := Kᵒᵈ) h.hm j)

theorem rate_nonneg : 0 ≤ rate T m := fun j => mul_nonneg (sq_nonneg _) (h.hm j)

theorem rate_le : ∑ j, rate T m j ≤ cap T := by
  unfold rate cap
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left h.bound (sq_nonneg _)

theorem cap_nonneg : 0 ≤ cap T :=
  (Finset.sum_nonneg fun j _ => h.rate_nonneg j).trans h.rate_le

theorem patch_total (a b : Site → ℝ) (j : K) :
    ∑ i ∈ (f j).support, f j i * upper f A m a i * lower f B m b i ≤ rate T m j := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.total j)
    (sq_nonneg (Real.exp (8*T))))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hx := Finsupp.mem_support_iff.mp hi
  rw [h.upper_eq a hx,h.lower_eq b hx]
  have hb : boost m j * boost (K := Kᵒᵈ) m j ≤ Real.exp (8*T)^2 := by
    rw [sq]
    exact mul_le_mul (boost_le h.hm h.bound j) (boost_le (K := Kᵒᵈ) h.hm h.bound j)
      (zero_le_one.trans (one_le_boost (K := Kᵒᵈ) h.hm j)) (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hb
    (mul_nonneg (mul_nonneg (h.pos j i) h.ha.le) (h.hb j).le))
  ring

theorem patch_apart (a b : Site → ℝ) (j k : K) (hjk : j ≠ k)
    (x y : Site) (hx : f j x ≠ 0) (hy : f k y ≠ 0) :
    edge ν x y ≤ upper f A m a x * lower f B m b y / 4 :=
  (h.apart j k hjk x y hx hy).trans (div_le_div_of_nonneg_right
    (mul_le_mul (h.le_upper a hx) (h.le_lower b hy) (h.hb k).le
      (h.ha.le.trans (h.le_upper a hx))) (by norm_num))

end Ordered
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Layer
