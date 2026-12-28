module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Opening

/-! The cost of refining a fixed opening. The logarithmic loss
has an explicit primitive on the dyadic mesh. Monotonicity fills
the intervals between successive doublings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio

open Filter MeasureTheory Set Real
open scoped Topology
open Loop.Lattice (angle_pos half_angle)


variable {A : ℝ} {n l : ℕ}

def loss (n : ℕ) := arc n ^ 2 * log (exp 1 / arc n)

def remainder (A : ℝ) (n : ℕ) :=
  4 * π * A * (arc n * log (2 * exp 1 / arc n))

theorem vanish (A : ℝ) : Tendsto (remainder A) atTop (𝓝 0) := by
  have hh := arc_tendsto.mono_right nhdsWithin_le_nhds
  have hv := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num : (0:ℝ)<1)
  have he := ((hh.mul_const (log (2 * exp 1))).sub (hv.comp arc_tendsto)).const_mul (4 * π * A)
  rw [zero_mul,sub_zero,mul_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with j hj
  rw [remainder,log_div (by positivity) (angle_pos hj).ne',Function.comp_apply,rpow_one]
  ring

theorem drop (A : ℝ) (hn : 0 < n) :
    remainder A n - remainder A (2*n) = 16 * n * (A * loss n) := by
  have hn' : 0 < arc n := angle_pos hn
  have h₂ := half_pos hn'
  have hw : 8 * n * arc n = π := by
    rw [arc,mul_div_cancel₀ _ (by positivity : (8:ℝ)*n ≠ 0)]
  unfold remainder loss
  rw [half_angle,log_div (by positivity) hn'.ne',log_div (by positivity) h₂.ne',
    log_div hn'.ne' two_ne_zero,log_div (exp_pos _).ne' hn'.ne',
    log_mul two_ne_zero (exp_pos _).ne']
  linear_combination (2*A*arc n*(log (exp 1) - log (arc n))) * hw.symm

theorem nonnegative (hA : 0 ≤ A) : ∀ᶠ n in atTop, 0 ≤ remainder A n := by
  have hh := arc_tendsto.mono_right nhdsWithin_le_nhds
  filter_upwards [eventually_gt_atTop 0,hh.eventually_le_const
    (by positivity : (0:ℝ) < 2 * exp 1)] with n hn he
  exact mul_nonneg (by positivity) (mul_nonneg (angle_pos hn).le
    (log_nonneg ((one_le_div (angle_pos hn)).mpr he)))

theorem bound {v : ℕ → ℝ} (hn : 0 < n) (hl : n ≤ l)
    (ha : ∀ i j, n ≤ i → i ≤ j → v j ≤ v i)
    (hr : ∀ j ≥ n, 0 ≤ remainder A j)
    (hd : ∀ j ≥ n, v j - v (2*j) ≤ 16*j * (A * loss j)) :
    v n - v l ≤ remainder A n := by
  have hs (k : ℕ) : n ≤ 2^k*n :=
    le_mul_of_one_le_left (Nat.zero_le _) Nat.one_le_two_pow
  have hh (k : ℕ) : v n - v (2^k*n) ≤ remainder A n - remainder A (2^k*n) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Nat.mul_assoc]
      have ht := hd _ (hs k)
      rw [← drop A (hn.trans_le (hs k))] at ht
      linarith only [ht,ih]
  have hb : l ≤ 2^l * n := Nat.lt_two_pow_self.le.trans (le_mul_of_one_le_right
    (Nat.zero_le _) hn)
  linarith only [hh l, hr _ (hs l),ha l _ hl hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Ratio
end
