module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Atom

/-! At any positive fractional separation, the high-energy error
is exponentially small in the cutoff. The bound uses a shorter
positive separation and allows the equal-time variance to diverge. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Transfer

open MeasureTheory

variable {N m d : ℕ} {R : ℝ}

private theorem pointwise (x : Interval) (h : N ≤ m * d) (k : ℕ) :
    x.val ^ (m + k) ≤ Real.exp (R * d) *
      (if ((bin N x).val : ℝ) ≤ R * d then x.val ^ N else 0) + Real.exp (-R) * x.val ^ k := by
  have hx := x.property
  by_cases he : Real.exp (-(R * d)) ≤ x.val ^ N
  · have hp := (Real.exp_pos _).trans_le he
    have hu : -Real.log (x.val ^ N) ≤ R * d := by
      rw [neg_le]
      exact (Real.le_log_iff_exp_le hp).mpr he
    have hb : ((bin N x).val : ℝ) ≤ R * d := by
      have ha : (bin N x).val ≤ ⌊-Real.log (x.val ^ N)⌋₊ := min_le_left _ _
      have hn := neg_nonneg.mpr (Real.log_nonpos hp.le (pow_le_one₀ hx.1 hx.2))
      exact le_trans (Nat.cast_le.mpr ha) ((Nat.floor_le hn).trans hu)
    rw [ite_eq_left hb]
    have hh := mul_le_mul_of_nonneg_left he (Real.exp_pos (R * d)).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hh
    exact (pow_le_one₀ hx.1 hx.2).trans (hh.trans (le_add_of_nonneg_right
      (mul_nonneg (Real.exp_pos _).le (pow_nonneg hx.1 _))))
  · have hm : x.val ^ m < Real.exp (-R) := by
      apply lt_of_pow_lt_pow_left₀ d (Real.exp_pos _).le
      rw [← pow_mul, ← Real.exp_mul_natCast, neg_mul]
      exact (pow_le_pow_of_le_one hx.1 hx.2 h).trans_lt (lt_of_not_ge he)
    rw [pow_add]
    refine le_trans (mul_le_mul_of_nonneg_right hm.le (pow_nonneg hx.1 k))
      (le_add_of_nonneg_left (mul_nonneg (Real.exp_pos _).le ?_))
    split
    · exact pow_nonneg hx.1 _
    · exact le_rfl

theorem shorter (μ : FiniteMeasure Interval) (h : N ≤ m * d) (k : ℕ) (R : ℝ) :
    (∫ x, x.val ^ (m + k) ∂μ.toMeasure) ≤
      Real.exp (R * d) * (band μ N).low (R * d) +
        Real.exp (-R) * (∫ x, x.val ^ k ∂μ.toMeasure) := by
  let f (i : Fin (N + 1)) : ℝ := if (i.val : ℝ) ≤ R * d then 1 else 0
  have hi : Integrable
      (fun x : Interval => if ((bin N x).val : ℝ) ≤ R * d then x.val ^ N else 0)
      μ.toMeasure := by
    have he : (fun x : Interval => if ((bin N x).val : ℝ) ≤ R * d then x.val ^ N else 0) =
        fun x => ∑ i, f i * weight N i x := by
      funext x
      have hsum : ∑ i, f i * weight N i x = f (bin N x) * x.val ^ N := by simp [weight]
      rw [hsum]
      simp [f, ite_mul]
    rw [he]
    exact integrable_finsetSum _ fun i _ => (integrable_weight μ N i).const_mul (f i)
  rw [low, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul _) ((integrable_power μ k).const_mul _)]
  exact integral_mono (integrable_power μ _)
    ((hi.const_mul _).add ((integrable_power μ k).const_mul _)) fun x => pointwise x h k

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Transfer
end
