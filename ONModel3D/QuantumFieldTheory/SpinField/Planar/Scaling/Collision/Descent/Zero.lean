module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent.Definition

/-! A bound of order `k` at the origin kills the lower coefficients.
For each member of the pencil, the surviving translated monomial
is determined by the value of the original polynomial at zero. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent

open Filter Polynomial
open scoped Topology

theorem coeff_zero {k : ℕ} {a : ℕ → ℝ} {b C : ℝ}
    (h : ∀ r : ℝ, r ≠ 0 → |∑ i ∈ Finset.range (k + 1), r ^ i * a i| ≤ |b| * (C * |r|) ^ k)
    {j : ℕ} (hj : j < k) : a j = 0 := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    let q (r : ℝ) := ∑ i ∈ Finset.range (k + 1), r ^ (i - j) * a i
    have factor (r : ℝ) : r ^ j * q r = ∑ i ∈ Finset.range (k + 1), r ^ i * a i := by
      unfold q
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases lt_or_ge i j with hi | hi
      · rw [ih i hi (hi.trans hj), mul_zero, mul_zero, mul_zero]
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hi]
    have q0 : q 0 = a j := by
      unfold q
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr (by omega)), Nat.sub_self,
        pow_zero, one_mul]
      intro i _ hi
      rcases lt_or_gt_of_ne hi with hi | hi
      · rw [ih i hi (hi.trans hj), mul_zero]
      rw [zero_pow (Nat.sub_pos_of_lt hi).ne', zero_mul]
    have t : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have tq : Tendsto q (𝓝[>] 0) (𝓝 (q 0)) :=
      tendsto_finsetSum _ fun i _ => (t.pow (i - j)).mul_const (a i)
    have tb := (t.pow (k - j)).const_mul (|b| * C ^ k)
    have hs : ∀ᶠ r : ℝ in 𝓝[>] 0, |q r| ≤ |b| * C ^ k * r ^ (k - j) := by
      filter_upwards [self_mem_nhdsWithin] with r hr
      change 0 < r at hr
      refine (mul_le_mul_iff_right₀ (pow_pos hr j)).mp ?_
      calc
        r ^ j * |q r| = |r ^ j * q r| := by rw [abs_mul, abs_of_pos (pow_pos hr j)]
        _ ≤ |b| * (C * |r|) ^ k := by rw [factor]; exact h r hr.ne'
        _ = r ^ j * (|b| * C ^ k * r ^ (k - j)) := by
          rw [abs_of_pos hr, mul_pow, ← mul_assoc, mul_left_comm (r ^ j), ← pow_add,
            Nat.add_sub_of_le hj.le]
    have bound := le_of_tendsto_of_tendsto tq.abs tb hs
    rw [q0, zero_pow (Nat.sub_pos_of_lt hj).ne', mul_zero] at bound
    exact abs_eq_zero.mp (bound.antisymm (abs_nonneg _))

variable {d : ℕ} {P : ℕ → ℝ[X]}

theorem Pencil.formula (h : Pencil d P)
    (hz : ∀ j k, j < k → k ≤ d → short d P j k = 0) {j : ℕ} (hj : j ≤ d) :
    P j = C ((P j).coeff 0) * base d ^ (d - j) := by
  let q := (P j).comp (X - C (d : ℝ))
  let c := q.coeff (d - j)
  have hd : q.natDegree ≤ d - j := by
    unfold q
    rw [natDegree_comp, natDegree_X_sub_C, mul_one]
    exact h.degree j hj
  have hq : q = C c * X ^ (d - j) := by
    ext i
    rw [coeff_C_mul_X_pow]
    split
    · next e => rw [e]
    · next he =>
        rcases lt_or_gt_of_ne he with hi | hi
        · have h0 := hz j (d - i) (by omega) (by omega)
          unfold short at h0
          rwa [show d - (d - i) = i by omega] at h0
        exact coeff_eq_zero_of_natDegree_lt (hd.trans_lt hi)
  have hp : P j = C c * (X + C (d : ℝ)) ^ (d - j) := by
    have he := congrArg (fun p : ℝ[X] => p.comp (X + C (d : ℝ))) hq
    simpa only [q, comp_assoc, sub_comp, X_comp, C_comp, add_sub_cancel_right,
      comp_X, mul_comp, pow_comp] using he
  have h0 : (P j).coeff 0 = c * (d : ℝ) ^ (d - j) := by
    rw [hp, coeff_zero_eq_eval_zero]
    simp
  have he : C (d : ℝ) * base d = X + C (d : ℝ) := by
    have hne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr h.pos).ne'
    rw [base, mul_add, mul_one, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hne, map_one,
      one_mul, add_comm]
  rw [h0, map_mul, map_pow, mul_assoc, ← mul_pow, he]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Descent
