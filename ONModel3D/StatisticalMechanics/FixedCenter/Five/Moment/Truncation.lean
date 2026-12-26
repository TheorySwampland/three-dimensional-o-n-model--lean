module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment.Reading
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Tail
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Slope.Decay

/-! Truncate each angular series at one site. The shifted factor pays its own
high-count tail. The ordinary factor has exponentially small relative error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment

open Angular Set Real

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V}
  {J : E → ℝ} {D : ℝ} {w : V → ℝ}

def decay (D : ℝ) (K : ℕ) := exp (D^2 / 2 * exp 1) * exp (-(K:ℝ))

def trunc (u v : E → V) (J s : E → ℝ) (w : V → ℝ) (i : V) (K : ℕ) :=
  Slope.low (coeff u v J s w i) K (w i)

variable (h : Network u v J D)
include h

private theorem expansion (s : E → ℝ) (hw : 0 ≤ w) (i : V) :
    Slope.Expansion (coeff u v J s w i)
      (fun y => Z u v J s (Function.update w i y))
      (fun y => slope u v J s (Function.update w i y) i * Z u v J s (Function.update w i y)) :=
  ⟨coeff_nonneg h s hw i, fun _ hy => hasSum_coeff h s hw i hy.1,
    fun _ hy => hasSum_deriv h s hw i hy.1⟩

theorem trunc_mem (s : E → ℝ) (hw : w ∈ Icc 0 1) (i : V) (K : ℕ) :
    trunc u v J s w i K ∈ Icc 0 (Z u v J s w) := by
  have hx : w i ∈ Icc (0:ℝ) 1 := ⟨hw.1 i, hw.2 i⟩
  refine ⟨?_, ?_⟩
  · rw [trunc, Slope.low_eq]
    exact Finset.sum_nonneg fun n _ => mul_nonneg (coeff_nonneg h s hw.1 i n) (pow_nonneg hx.1 _)
  · simpa only [Function.update_eq_self, trunc] using (expansion h s hw.1 i).low_le K hx

theorem trunc_cost (s : E → ℝ) (hw : w ∈ Icc 0 1) (i : V) (K : ℕ) :
    Z u v J s w - trunc u v J s w i K ≤ tail u v J s w i K * Z u v J s w := by
  have hx : w i ∈ Icc (0:ℝ) 1 := ⟨hw.1 i, hw.2 i⟩
  have hs := (hasSum_nat_add_iff' (K+1)).mpr (hasSum_coeff h s hw.1 i hx.1)
  rw [Function.update_eq_self] at hs
  rw [tail, div_mul_cancel₀ _ (Z_pos h s w).ne', trunc, Slope.low_eq]
  simp only [Nat.cast_lt]
  refine hasSum_le (fun j => ?_) hs ((expansion h s hw.1 i).sum_tail K hx)
  exact le_mul_of_one_le_right (mul_nonneg (coeff_nonneg h s hw.1 i _) (pow_nonneg hx.1 _))
    (by exact_mod_cast (show 1 ≤ j+(K+1) by omega))

theorem ordinary_cost (hw : w ∈ Icc 0 1) (i : V) (K : ℕ) :
    Z u v J 0 w - trunc u v J 0 w i K ≤ decay D K * Z u v J 0 w := by
  have hx : w i ∈ Icc (0:ℝ) 1 := ⟨hw.1 i, hw.2 i⟩
  have hf := hasSum_coeff h 0 hw.1 i hx.1
  rw [Function.update_eq_self] at hf
  have hg := hasSum_coeff h 0 hw.1 i (exp_pos 1).le
  have ht := Slope.series_bound hf hg
    (fun n => mul_nonneg (coeff_nonneg h 0 hw.1 i n) (pow_nonneg hx.1 _)) (fun n => by
      rw [← exp_natCast_mul, mul_one]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (coeff_nonneg h 0 hw.1 i n) (pow_le_one₀ hx.1 hx.2))
        (exp_pos _).le)
  have hc := coeff_test h 0 hw.1 i 0 hx.1
  rw [pow_zero, mul_one, coeff_zero h 0 hw.1, Function.update_eq_self] at hc
  rw [trunc, Slope.low_eq]
  refine (le_abs_self _).trans ((ht.2 K).trans ?_)
  rw [decay, mul_right_comm, Z_zero, Z_zero]
  rw [Z_zero, Z_zero] at hc
  exact mul_le_mul_of_nonneg_right ((tableSum_update_le h hw i (exp_pos 1).le).trans
    (mul_le_mul_of_nonneg_left hc (exp_pos _).le)) (exp_pos _).le

theorem product_cost (s : E → ℝ) (hw : w ∈ Icc 0 1) {y : V → ℝ} (hy : y ∈ Icc 0 1)
    (i : V) (K : ℕ) :
    |Z u v J s w * Z u v J 0 y - trunc u v J s w i K * trunc u v J 0 y i K| ≤
      Z u v J s w * Z u v J 0 y * tail u v J s w i K + decay D K * (Z u v J s w * Z u v J 0 y) := by
  have hx := trunc_mem h s hw i K
  have hz := trunc_mem h 0 hy i K
  have ha := mul_le_mul_of_nonneg_right (trunc_cost h s hw i K) (Z_pos h 0 y).le
  have hb := mul_le_mul_of_nonneg_left (ordinary_cost h hy i K) (Z_pos h s w).le
  have hc := mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hz.2)
  rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul hx.2 hz.2 hz.1 (Z_pos h s w).le))]
  linarith only [ha, hb, hc]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Moment
end
