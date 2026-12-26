module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Cost
import Mathlib.Tactic.FieldSimp

/-! The three-point sampling bound in xy-cft/endpoint/perturb.md.
An ordered triple either has all three pairs outside the specified set
or is counted by at least one of the three ordered projections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Payment

variable {I : Type} [Fintype I] {m : I → ℝ}

theorem cube_le (hm : 0 ≤ m) (A : Finset (I × I)) :
    (∑ i, m i) ^ 3 ≤ 3 * (∑ i, m i) * (∑ a ∈ A, m a.1 * m a.2) +
      ∑ a ∈ separated A, m a.1 * m a.2.1 * m a.2.2 := by
  classical
  let p (i j : I) := if (i,j) ∈ A then m i * m j else 0
  let q (a : I × I × I) := m a.1 * m a.2.1 * m a.2.2
  have hp (i j : I) : 0 ≤ p i j := ite_nonneg (mul_nonneg (hm i) (hm j)) le_rfl
  have hq (a : I × I × I) : 0 ≤ q a :=
    mul_nonneg (mul_nonneg (hm _) (hm _)) (hm _)
  have h (a : I × I × I) :
      q a ≤ p a.1 a.2.1 * m a.2.2 + p a.1 a.2.2 * m a.2.1 + m a.1 * p a.2.1 a.2.2 +
        (if apart A a then q a else 0) := by
    rcases a with ⟨i,j,k⟩
    have h1 := mul_nonneg (hp i j) (hm k)
    have h2 := mul_nonneg (hp i k) (hm j)
    have h3 := mul_nonneg (hm i) (hp j k)
    have h4 := ite_nonneg (p := apart A (i,j,k)) (hq (i,j,k)) le_rfl
    by_cases hij : (i,j) ∈ A
    · have he : q (i,j,k) = p i j * m k := by simp [q, p, hij]
      exact he.le.trans (((le_add_of_nonneg_right h2).trans (le_add_of_nonneg_right h3)).trans
        (le_add_of_nonneg_right h4))
    by_cases hik : (i,k) ∈ A
    · have he : q (i,j,k) = p i k * m j := by simp [q, p, hik, mul_right_comm]
      exact he.le.trans (((le_add_of_nonneg_left h1).trans (le_add_of_nonneg_right h3)).trans
        (le_add_of_nonneg_right h4))
    by_cases hjk : (j,k) ∈ A
    · have he : q (i,j,k) = m i * p j k := by simp [q, p, hjk, mul_assoc]
      exact he.le.trans ((le_add_of_nonneg_left (add_nonneg h1 h2)).trans
        (le_add_of_nonneg_right h4))
    rw [ite_eq_left (show apart A (i,j,k) from ⟨hij,hik,hjk⟩)]
    exact le_add_of_nonneg_left (add_nonneg (add_nonneg h1 h2) h3)
  have hp' : (∑ i, ∑ j, p i j) = ∑ a ∈ A, m a.1 * m a.2 := by
    have hs := Finset.sum_ite_mem Finset.univ A (fun a => m a.1 * m a.2)
    rw [Finset.univ_inter, Fintype.sum_prod_type] at hs
    exact hs
  have hq' : ∑ a, q a = (∑ i, m i)^3 := by
    simp only [Fintype.sum_prod_type, q, pow_succ, pow_zero, one_mul, ← Finset.mul_sum,
      ← Finset.sum_mul]
  have h12 : (∑ a : I × I × I, p a.1 a.2.1 * m a.2.2) =
      (∑ a ∈ A, m a.1 * m a.2) * ∑ i, m i := by
    rw [← hp']
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  have h13 : (∑ a : I × I × I, p a.1 a.2.2 * m a.2.1) =
      (∑ a ∈ A, m a.1 * m a.2) * ∑ i, m i := by
    rw [← h12]
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
  have h23 : (∑ a : I × I × I, m a.1 * p a.2.1 a.2.2) =
      (∑ i, m i) * ∑ a ∈ A, m a.1 * m a.2 := by
    rw [← hp']
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
  have hc := Finset.sum_le_sum (s := Finset.univ) fun a _ => h a
  rw [hq', Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h12, h13, h23, ← Finset.sum_filter] at hc
  exact hc.trans_eq (by unfold separated q; ring)

private theorem scalar {M P T K t : ℝ} (hp : 0 ≤ P) (hT : 0 ≤ T)
    (hK : 0 < K) (ht : 0 < t) (hc : M ^ 3 ≤ 3 * M * P + T) :
    max 0 (M - (K + (4*t)⁻¹)) ≤ t * (3 * P + K⁻¹ * T) := by
  have hn : 0 ≤ t * (3 * P + K⁻¹ * T) := by positivity
  refine max_le hn ?_
  by_cases h : M ≤ K
  · exact (sub_nonpos.mpr (h.trans (le_add_of_nonneg_right (by positivity)))).trans hn
  have hM := lt_of_not_ge h
  have hT' : T ≤ M * (K⁻¹ * T) := by
    rw [← mul_assoc, ← div_eq_mul_inv]
    exact le_mul_of_one_le_left hT ((one_le_div hK).mpr hM.le)
  have hs : M ^ 2 ≤ 3 * P + K⁻¹ * T := by
    apply le_of_mul_le_mul_left _ (hK.trans hM)
    rw [mul_add, ← pow_succ', mul_left_comm M 3, ← mul_assoc]
    exact hc.trans (add_le_add le_rfl hT')
  have hy : M ≤ (4*t)⁻¹ + t * M ^ 2 := by
    field_simp
    nlinarith only [sq_nonneg (2*t*M-1)]
  linarith only [hy, hK, mul_le_mul_of_nonneg_left hs ht.le]

/-- A bound on the excess over the cutoff by a short-pair sum and a
separated three-point sum. No symmetry or reflexivity is imposed on A. -/
theorem excess_le (hm : 0 ≤ m) (A : Finset (I × I)) {K t : ℝ} (hK : 0 < K) (ht : 0 < t) :
    max 0 ((∑ i, m i) - (K + (4*t)⁻¹)) ≤ t *
      (3 * (∑ a ∈ A, m a.1 * m a.2) +
        K⁻¹ * ∑ a ∈ separated A, m a.1 * m a.2.1 * m a.2.2) :=
  scalar (Finset.sum_nonneg fun _ _ => mul_nonneg (hm _) (hm _))
    (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hm _) (hm _)) (hm _))
    hK ht (cube_le hm A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Response.Payment
