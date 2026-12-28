module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Summation of adjacent-scale errors in the stress calibration

The response coefficient `c` and the measured factor `w` have different roles.
Only the former has a summable modulus on dyadic blocks. The Ward test gives
`c n * w n → 1` with no rate. These are the two inputs (3) and (6) of
`xy-stress/unit.md` for either cubic part.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Filter Real
open scoped Topology

private theorem log_sub_bound {x y E : ℝ} (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y)
    (he : 0 ≤ E) (h : x - y ≤ E) : log x - log y ≤ 4 * E := by
  have hx' : 0 < x := by linarith
  have hy' : 0 < y := by linarith
  rw [← log_div hx'.ne' hy'.ne']
  apply (log_le_sub_one_of_pos (div_pos hx' hy')).trans
  rw [div_sub_one hy'.ne', div_le_iff₀ hy']
  linarith only [h, mul_le_mul_of_nonneg_left hy he]

private theorem log_dist_weighted {w x y E : ℝ} (hw : 0 < w) (hx : 1 / 2 ≤ x * w)
    (h : |y - x| * w ≤ E) (hE : E ≤ 1 / 4) :
    dist (log x) (log y) ≤ 4 * E := by
  have he := (mul_nonneg (abs_nonneg _) hw.le).trans h
  rw [← abs_of_pos hw, ← abs_mul, sub_mul, abs_sub_le_iff] at h
  have hy : 1 / 4 ≤ y * w := by linarith only [h.2, hx, hE]
  have hx' := pos_of_mul_pos_left (lt_of_lt_of_le one_half_pos hx) hw.le
  have hy' := pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) hy) hw.le
  rw [Real.dist_eq, ← add_sub_add_right_eq_sub (log x) (log y) (log w),
      ← log_mul hx'.ne' hw.ne', ← log_mul hy'.ne' hw.ne', abs_sub_le_iff]
  have hlo : 1 / 4 ≤ x * w := by linarith only [hx]
  exact ⟨log_sub_bound hlo hy he h.2, log_sub_bound hy hlo he h.1⟩

private theorem log_limit_of_dyadic_blocks {f d : ℕ → ℝ} (hs : Summable d)
    (h : ∀ᶠ j : ℕ in atTop, ∀ m, 2 ^ j ≤ m → m ≤ 2 * 2 ^ j →
      dist (f (2 ^ j)) (f m) ≤ d j) :
    ∃ a, Tendsto f atTop (𝓝 a) := by
  let u := fun j : ℕ => f (2 ^ j)
  have hu : Summable (fun j => dist (u j) (u j.succ)) := by
    apply hs.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [h] with j hj
    rw [Real.norm_eq_abs, abs_of_nonneg dist_nonneg]
    dsimp [u]
    rw [pow_succ']
    exact hj _ (by rw [two_mul]; exact Nat.le_add_right _ _) le_rfl
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist hu)
  have ht : Tendsto (Nat.log 2) atTop atTop := by
    refine tendsto_atTop.mpr fun j => ?_
    filter_upwards [eventually_ge_atTop (2 ^ j)] with n hn using
      Nat.le_log_of_pow_le Nat.one_lt_two hn
  refine ⟨a, (ha.comp ht).congr_dist ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hs.tendsto_atTop_zero.comp ht) (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [ht.eventually h, eventually_gt_atTop 0] with m hm hm'
  apply hm _ (Nat.pow_log_le_self _ hm'.ne')
  rw [← pow_succ']
  exact (Nat.lt_pow_succ_log_self Nat.one_lt_two _).le

/-- The measured lattice factor has a positive limit, with inverse given by
the limiting response coefficient. Small integer values of the coefficient
may have either sign. Only the errors at the powers of two are summed. -/
theorem exists_factor_limit_of_dyadic {w c e : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hc : Tendsto (fun n => c n * w n) atTop (𝓝 1))
    (hstep : ∀ᶠ n in atTop, ∀ m, n ≤ m → m ≤ 2 * n → |c m - c n| * w n ≤ e n)
    (hs : Summable (fun j : ℕ => e (2 ^ j))) :
    ∃ l : ℝ, 0 < l ∧ Tendsto w atTop (𝓝 l) ∧ Tendsto c atTop (𝓝 l⁻¹) := by
  have hlow := hc.eventually_const_le (show (1 / 2 : ℝ) < 1 by norm_num)
  have hp : Tendsto (fun j : ℕ => 2 ^ j : ℕ → ℕ) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two
  have hlog : ∃ a, Tendsto (fun n => log (c n)) atTop (𝓝 a) := by
    apply log_limit_of_dyadic_blocks (hs.mul_left 4)
    filter_upwards [hp.eventually hlow, hp.eventually hstep,
      hs.tendsto_atTop_zero.eventually_le_const (show (0 : ℝ) < 1 / 4 by norm_num)]
      with j hj hstep' hsmall m h₁ h₂
    exact log_dist_weighted (hw _) hj (hstep' m h₁ h₂) hsmall
  obtain ⟨a, ha⟩ := hlog
  have hpos : ∀ᶠ n in atTop, 0 < c n := by
    filter_upwards [hlow] with n hn using
      pos_of_mul_pos_left (one_half_pos.trans_le hn) (hw n).le
  have hlim : Tendsto c atTop (𝓝 (exp a)) := by
    apply ha.rexp.congr'
    filter_upwards [hpos] with n hn using exp_log hn
  refine ⟨(exp a)⁻¹, inv_pos.mpr (exp_pos _), ?_, by rwa [inv_inv]⟩
  rw [← one_div]
  apply (hc.div hlim (exp_pos a).ne').congr'
  filter_upwards [hpos] with n hn using mul_div_cancel_left₀ (w n) hn.ne'


/-- The error after inserting a lower bound on `log (1 / h n)` in the
adjacent-scale estimate. -/
def stretchedError (a δ : ℝ) (n : ℕ) : ℝ := exp (-(a * (log (n : ℝ)) ^ δ))

theorem stretchedError_pos (a δ : ℝ) (n : ℕ) : 0 < stretchedError a δ n :=
  exp_pos _

/-- At the dyadic scales the stretched exponential of `log n` is summable
for every positive exponent, including exponents less than one. -/
theorem summable_stretchedError_dyadic {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) :
    Summable (fun j : ℕ => stretchedError a δ (2 ^ j)) := by
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hb := (isLittleO_log_rpow_atTop hδ).bound
    (show 0 < a * (log 2) ^ δ / 2 by positivity)
  apply (summable_nat_rpow.mpr (show (-2 : ℝ) < -1 by norm_num)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,
    eventually_gt_atTop 0] with j hj hj'
  rw [Real.norm_eq_abs, abs_of_pos (stretchedError_pos ..), stretchedError, Nat.cast_pow,
    Nat.cast_ofNat, log_pow, mul_rpow (Nat.cast_nonneg _) hl.le,
    rpow_def_of_pos (Nat.cast_pos.mpr hj') (-2), exp_le_exp]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _)] at hj
  linarith only [(le_abs_self _).trans hj]

/-- Split off half of the exponential decay for the starting scale and
use the rest to sum over its integer multiples. -/
theorem stretchedError_mul_le {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ)
    {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    stretchedError a δ (n * m) ≤ stretchedError (a / 2) δ n * stretchedError (a / 2) δ m := by
  have h₁ : 0 ≤ log (n : ℝ) := log_nonneg (by exact_mod_cast hn)
  have h₂ : 0 ≤ log (m : ℝ) := log_nonneg (by exact_mod_cast hm)
  unfold stretchedError
  rw [← exp_add, exp_le_exp, Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr hn).ne' (Nat.cast_pos.mpr hm).ne']
  have hleft := rpow_le_rpow h₁ (le_add_of_nonneg_right h₂) hδ
  have hright := rpow_le_rpow h₂ (le_add_of_nonneg_left h₁) hδ
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hleft hright) ha]


/-- A response with a dyadic increment bound and a known limit inherits
a quantitative tail bound starting at every sufficiently large integer. -/
theorem rate_of_dyadic_stretched {a δ C L : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hC : 0 < C)
    {c : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 L))
    (hstep : ∀ᶠ n in atTop, |c (2 * n) - c n| ≤ C * stretchedError a δ n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, |c n - L| ≤ D * stretchedError (a / 2) δ n := by
  let d := fun j : ℕ => stretchedError (a / 2) δ (2 ^ j)
  have hs : Summable d := summable_stretchedError_dyadic (half_pos ha) hδ
  have hd := hs.tsum_pos (fun _ => (stretchedError_pos ..).le) 0 (stretchedError_pos ..)
  refine ⟨C * ∑' j, d j, mul_pos hC hd, ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hstep
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  let u := fun j : ℕ => c (n * 2 ^ j)
  have hu : Tendsto u atTop (𝓝 L) := by
    apply hc.comp
    exact tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left (2 ^ j) hn')
      (tendsto_pow_atTop_atTop_of_one_lt Nat.one_lt_two)
  have hbound : ∀ j : ℕ, dist (u j) (u j.succ) ≤ C * stretchedError (a / 2) δ n * d j := by
    intro j
    have hj : 0 < (2 : ℕ) ^ j := pow_pos (by decide) _
    dsimp [u, d]
    rw [Real.dist_eq, abs_sub_comm, pow_succ', mul_left_comm n 2]
    apply (hN _ (hn.trans (Nat.le_mul_of_pos_right n hj))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (stretchedError_mul_le ha.le hδ.le hn' hj) hC.le
  have ht := dist_le_tsum_of_dist_le_of_tendsto₀ _ hbound (hs.mul_left _) hu
  simp only [u, pow_zero, mul_one, Real.dist_eq, tsum_mul_left] at ht
  exact ht.trans_eq (mul_right_comm ..)

/-- The rate obtained from the true response controls its projection
coefficient `c`. No rate is required for the measured factor `w`. -/
theorem exists_factor_limit_of_stretched {w c : ℕ → ℝ} (hw : ∀ n, 0 < w n)
    (hc : Tendsto (fun n => c n * w n) atTop (𝓝 1))
    {a δ C : ℝ} (ha : 0 < a) (hδ : 0 < δ) (hC : 0 < C)
    (hstep : ∀ᶠ n in atTop, ∀ m, n ≤ m → m ≤ 2 * n →
      |c m - c n| * w n ≤ C * stretchedError a δ n) :
    ∃ l : ℝ, 0 < l ∧ Tendsto w atTop (𝓝 l) ∧ Tendsto c atTop (𝓝 l⁻¹) ∧
      ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, |c n - l⁻¹| ≤ D * stretchedError (a / 2) δ n := by
  obtain ⟨l, hl, hw', hc'⟩ := exists_factor_limit_of_dyadic hw hc hstep
    ((summable_stretchedError_dyadic ha hδ).mul_left C)
  refine ⟨l, hl, hw', hc', rate_of_dyadic_stretched ha hδ (div_pos hC (half_pos hl)) hc' ?_⟩
  filter_upwards [hstep, hw'.eventually_const_le (half_lt_self hl)] with n hn hn'
  rw [div_mul_eq_mul_div, le_div_iff₀ (half_pos hl)]
  exact (mul_le_mul_of_nonneg_left hn' (abs_nonneg _)).trans
    (hn _ (by rw [two_mul]; exact Nat.le_add_right _ _) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
