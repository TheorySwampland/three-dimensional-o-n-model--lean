module

public import ONModel3D.StatisticalMechanics.LeeYang.Expansion
public import ONModel3D.StatisticalMechanics.LeeYang.ComplexLine
public import ONModel3D.StatisticalMechanics.LeeYang.Nonvanishing

/-! Evaluation of the approximants along a complex multiple of a real
direction, first from a real base point and then from a complex one.
The derivatives at the base point control the whole line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LeeYang

open Filter MvPolynomial MeasureTheory Metric
open scoped Topology

variable {I : Type*} [Fintype I] {N : ℕ+} {a : Fin N} {x u v : Axis I N → ℝ}
  {P : ℕ → MvPolynomial (Axis I N) ℝ} {W : (I → Spin N) → ℂ} {M : ℝ}

/-- A real polynomial at a complex point. -/
abbrev complexEval {ι : Type*} (z : ι → ℂ) (Q : MvPolynomial ι ℝ) : ℂ :=
  eval₂ Complex.ofRealHom z Q

/-- Translate a point by a complex multiple of a real vector. -/
def along {ι : Type*} (z : ι → ℂ) (v : ι → ℝ) (t : ℂ) : ι → ℂ := fun i => z i + t * (v i : ℂ)

theorem complexEval_iterate {ι : Type*} [Fintype ι] (Q : MvPolynomial ι ℝ) (z : ι → ℂ)
    (v : ι → ℝ) (n : ℕ) :
    complexEval z ((dir v)^[n] Q) = n.factorial * (complexLine Q z v).coeff n := by
  have hd : (Polynomial.derivative^[n]) (complexLine Q z v) = complexLine ((dir v)^[n] Q) z v := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, derivative_complexLine,
        Function.iterate_succ_apply']
  have he : (complexLine ((dir v)^[n] Q) z v).eval 0 = complexEval z ((dir v)^[n] Q) := by
    rw [eval_complexLine]
    simp only [zero_mul, add_zero]
  rw [← he, ← hd, ← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative,
    zero_add, Nat.descFactorial_self, nsmul_eq_mul]

theorem complexEval_along {ι : Type*} [Fintype ι] (Q : MvPolynomial ι ℝ) (z : ι → ℂ)
    (v : ι → ℝ) (t : ℂ) :
    complexEval (along z v t) Q = ∑' n : ℕ, t^n / n.factorial * complexEval z ((dir v)^[n] Q) := by
  have hn (n : ℕ) : t^n / n.factorial * complexEval z ((dir v)^[n] Q) =
      (complexLine Q z v).coeff n * t^n := by
    rw [complexEval_iterate]
    have := Nat.cast_ne_zero (R := ℂ).mpr n.factorial_ne_zero
    field_simp
  simp only [hn]
  rw [tsum_eq_sum (s := Finset.range ((complexLine Q z v).natDegree + 1))]
  · rw [← Polynomial.eval_eq_sum_range, eval_complexLine]
    rfl
  · intro n hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by simpa [Nat.lt_succ_iff] using hn), zero_mul]

theorem differentiable_along {ι : Type*} [Fintype ι] (Q : MvPolynomial ι ℝ) (z : ι → ℂ)
    (v : ι → ℝ) : Differentiable ℂ fun t => complexEval (along z v t) Q := by
  have he : (fun t => complexEval (along z v t) Q) = (complexLine Q z v).eval :=
    funext fun t => (eval_complexLine Q z v t).symm
  rw [he]
  exact (complexLine Q z v).differentiable

theorem series_integral {V : (I → Spin N) → ℂ} (hV : Continuous V) (hW : Continuous W) (t : ℂ) :
    (∑' n : ℕ, t^n / n.factorial * ∫ σ, V σ^n * W σ ∂prior I N) =
      ∫ σ, Complex.exp (t * V σ) * W σ ∂prior I N := by
  have h := tsum_exp_integral (prior I N) hW (hV.const_mul t) 1
  simp only [Complex.ofReal_one, one_mul] at h
  rw [← h]
  refine tsum_congr fun n => ?_
  simp only [mul_pow, mul_assoc, integral_const_mul]
  push_cast
  ring

theorem Reads.iterate_dir (h : Reads a x P W M) (hv : v none = 0) (n : ℕ) :
    Reads a x (fun m => (dir v)^[n] (P m)) (fun σ => signal a v σ^n * W σ) (M * mass v^n) := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    have hs := ih.differentiate hv
    simpa only [Function.iterate_succ_apply', pow_succ', mul_assoc, mul_left_comm M] using hs

theorem Reads.uniform (h : Reads a x P W M) (hv : v none = 0) {r : ℝ} (hr : 0 ≤ r) :
    TendstoUniformlyOn (fun m t => complexEval (along (fun i => (x i : ℂ)) v t) (P m))
      (fun t => ∫ σ, Complex.exp (t * signal a v σ) * W σ ∂prior I N) atTop (closedBall 0 r) := by
  have hu := series_uniform (M := M) (B := mass v)
    (f := fun n m => complexEval (fun i => (x i : ℂ)) ((dir v)^[n] (P m)))
    (g := fun n => ∫ σ, signal a v σ^n * W σ ∂prior I N) (fun n m => ?_) (fun n => ?_) hr
  · simpa only [complexEval_along, series_integral (continuous_signal a v) h.1] using hu
  · have := ((h.iterate_dir hv n).2.2 []).1 m
    simpa only [complexEval, eval₂_ofReal, mixed] using this
  · simpa only [complexEval, eval₂_ofReal] using (h.iterate_dir hv n).tendsto

/-- The bound does not depend on the approximant. -/
theorem Reads.along_le (h : Reads a x P W M) (hv : v none = 0) (t : ℂ) (m : ℕ) :
    ‖complexEval (along (fun i => (x i : ℂ)) v t) (P m)‖ ≤ M * Real.exp (‖t‖ * mass v) := by
  rw [complexEval_along]
  have hs := (NormedSpace.expSeries_div_hasSum_exp (‖t‖ * mass v)).mul_left M
  rw [← Real.exp_eq_exp_ℝ] at hs
  refine tsum_of_norm_bounded hs fun n => ?_
  have hb := ((h.iterate_dir hv n).2.2 []).1 m
  simp only [mixed] at hb
  rw [complexEval, eval₂_ofReal, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [mul_pow]
  ring

/-- Move from the point `x + i v` along the real direction `u`. -/
theorem Reads.uniform_complex (h : Reads a x P W M) (hv : v none = 0) (hu : u none = 0)
    {r : ℝ} (hr : 0 ≤ r) :
    TendstoUniformlyOn (fun m t => complexEval
        (along (along (fun i => (x i : ℂ)) v Complex.I) u t) (P m))
      (fun t => ∫ σ, Complex.exp (t * signal a u σ) *
        (Complex.exp (Complex.I * signal a v σ) * W σ) ∂prior I N) atTop (closedBall 0 r) := by
  let z := along (fun i => (x i : ℂ)) v Complex.I
  have hs := series_uniform (M := M * Real.exp (‖Complex.I‖ * mass v)) (B := mass u)
    (f := fun n m => complexEval z ((dir u)^[n] (P m)))
    (g := fun n => ∫ σ, signal a u σ^n * (Complex.exp (Complex.I * signal a v σ) * W σ) ∂prior I N)
    (fun n m => ?_) (fun n => ?_) hr
  · have h₁ (m : ℕ) (t : ℂ) := complexEval_along (P m) z u t
    have h₂ (t : ℂ) := series_integral (continuous_signal a u)
      (((continuous_signal a v).const_mul Complex.I).cexp.mul h.1) t
    refine (hs.congr (Eventually.of_forall fun m t _ => (h₁ m t).symm)).congr_right
      fun t _ => h₂ t
  · refine ((h.iterate_dir hu n).along_le hv Complex.I m).trans_eq ?_
    ring
  · have ht := ((h.iterate_dir hu n).uniform hv (r := 1) zero_le_one).tendsto_at
      (x := Complex.I) (by simp)
    simpa only [mul_left_comm (Complex.exp _)] using ht

end QFTModel.ONModel3D.StatisticalMechanics.LeeYang
end
