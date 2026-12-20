module

public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Ring

/-! Line energy and averaging for the block inequality following (1) in
longitudinal-zero/block.md. The estimates use only the norm triangle
inequality and the scalar Cauchy inequality. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

variable {E : Type*} [NormedAddCommGroup E]

theorem segment_norm_sq_le_of_le (f : ℕ → E) (n : ℕ) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) :
    ‖f i - f j‖^2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, ‖f (k+1) - f k‖^2 := by
  let d k := ‖f (k+1) - f k‖
  have hd {a b : ℕ} (hab : a ≤ b) (hb : b ≤ n) :
      dist (f a) (f b) ≤ ∑ k ∈ Finset.range n, d k := by
    refine (dist_le_Ico_sum_of_dist_le (d := d) hab ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => norm_nonneg _))
    · intro k _ _
      rw [dist_comm, dist_eq_norm]
    · exact fun k hk => Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hb)
  have h : ‖f i - f j‖ ≤ ∑ k ∈ Finset.range n, d k := by
    rw [← dist_eq_norm]
    rcases le_total i j with hij | hji
    · exact hd hij hj
    · exact (dist_comm _ _).trans_le (hd hji hi)
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  simpa only [Finset.card_range] using
    (sq_sum_le_card_mul_sum_sq (s := Finset.range n) (f := d))

theorem segment_norm_sq_le (f : ℕ → E) (n : ℕ) {i j : ℕ} (hi : i < n) (hj : j < n) :
    ‖f i - f j‖^2 ≤ (n : ℝ) * ∑ k ∈ Finset.range n, ‖f (k+1) - f k‖^2 :=
  segment_norm_sq_le_of_le f n hi.le hj.le

theorem segment_pair_sum_le_internal (f : ℕ → E) (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ‖f i.val - f j.val‖^2) ≤
      (n : ℝ)^3 * ∑ k ∈ Finset.range (n-1), ‖f (k+1) - f k‖^2 := by
  let D := ∑ k ∈ Finset.range (n-1), ‖f (k+1) - f k‖^2
  have hd : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (n : ℝ) * D := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      exact (segment_norm_sq_le_of_le f (n-1) (Nat.le_sub_one_of_lt i.isLt)
        (Nat.le_sub_one_of_lt j.isLt)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) hd)
    _ = (n : ℝ)^3 * D := by
      rw [Finset.sum_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, nsmul_eq_mul]
      ring

theorem segment_pair_sum_le (f : ℕ → E) (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, ‖f i.val - f j.val‖^2) ≤
      (n : ℝ)^3 * ∑ k ∈ Finset.range n, ‖f (k+1) - f k‖^2 :=
  (segment_pair_sum_le_internal f n).trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n 1))
      (fun _ _ _ => sq_nonneg _)) (pow_nonneg (Nat.cast_nonneg _) _))

theorem sum_sq_sub_average_le [NormedSpace ℝ E] {I : Type*} [Fintype I] [Nonempty I]
    (F : I → E) :
    (∑ i, ‖F i - (Fintype.card I : ℝ)⁻¹ • ∑ k, F k‖^2) ≤
      (Fintype.card I : ℝ)⁻¹ * ∑ i, ∑ j, ‖F i - F j‖^2 := by
  have hc : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : F i - (Fintype.card I : ℝ)⁻¹ • ∑ k, F k =
      (Fintype.card I : ℝ)⁻¹ • ∑ j, (F i - F j) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, smul_sub,
      ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hc.ne']
  rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
  refine (pow_le_pow_left₀ (mul_nonneg (inv_nonneg.mpr hc.le) (norm_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hc.le)) 2).trans ?_
  simpa only [Finset.card_univ, div_eq_inv_mul] using
    (sum_div_card_sq_le_sum_sq_div_card (s := Finset.univ) (f := fun j => ‖F i - F j‖))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
end
