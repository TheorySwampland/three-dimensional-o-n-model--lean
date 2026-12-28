module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey.Average
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring

/-!
# A compact limit of successively shorter averages

Start with a tent whose height exceeds the sum of all widths by one.
The increments are bounded by those widths, so every tail converges
uniformly, retaining a common compact support and a positive center.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey

open MeasureTheory Set Filter
open scoped Topology

variable {a s : ℝ} {f : ℝ → ℝ}

def height (s : ℝ) := 1 + tail s 0

def tent (s x : ℝ) := max (height s - |x|) 0

def level (s : ℝ) : ℕ → ℕ → ℝ → ℝ
  | _, 0 => tent s
  | k, n+1 => mean (width s k) (level s (k+1) n)

def limit (s : ℝ) (k : ℕ) (x : ℝ) :=
  tent s x + ∑' n, (level s k (n+1) x - level s k n x)

theorem height_pos (s : ℝ) : 0 < height s := add_pos_of_pos_of_nonneg one_pos (tail_nonneg _ _)

theorem tent_lipschitz (s x y : ℝ) : |tent s x - tent s y| ≤ |x-y| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, abs_sub_comm]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem continuous_level (s : ℝ) (k n : ℕ) : Continuous (level s k n) := by
  induction n generalizing k with
  | zero => exact (continuous_const.sub continuous_id.abs).max continuous_const
  | succ n ih => exact continuous_mean (ih (k+1)) _

theorem increment (s : ℝ) (k n : ℕ) (x : ℝ) :
    |level s k (n+1) x - level s k n x| ≤ width s (k+n) := by
  induction n generalizing k x with
  | zero =>
    have hp := width_pos s k
    have h : Continuous (tent s) := continuous_level s k 0
    change |mean (width s k) (tent s) x - tent s x| ≤ width s k
    have hh := contraction (x := x) (r := width s k) hp h
      (show Continuous (fun _ : ℝ => tent s x) from continuous_const) fun y hy =>
      (tent_lipschitz _ _ _).trans (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    rwa [mean_const hp] at hh
  | succ n ih =>
    change |mean (width s k) (level s (k+1) (n+1)) x -
      mean (width s k) (level s (k+1) n) x| ≤ width s (k+(n+1))
    rw [show k + (n + 1) = k + 1 + n by omega]
    exact contraction (width_pos _ _) (continuous_level _ _ _) (continuous_level _ _ _)
      fun y _ => ih _ y

theorem uniform (hs : 1 < s) (k : ℕ) :
    TendstoUniformly (level s k) (limit s k) atTop := by
  have h := tendstoUniformly_tsum_nat
    (f := fun n x => level s k (n+1) x - level s k n x) (tail_summable hs k)
    fun n x => (Real.norm_eq_abs _).trans_le (increment s k n x)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h ε hε] with n hn
  intro x
  have ht := hn x
  rw [Finset.sum_range_sub (fun m => level s k m x), level] at ht
  rw [← dist_sub_right _ _ (tent s x), limit, add_sub_cancel_left]
  exact ht

theorem continuous_limit (hs : 1 < s) (k : ℕ) : Continuous (limit s k) :=
  (uniform hs k).continuous (Eventually.of_forall (continuous_level s k)).frequently

theorem limit_step (hs : 1 < s) (k : ℕ) :
    limit s k = mean (width s k) (limit s (k+1)) := by
  funext x
  refine tendsto_nhds_unique (((uniform hs k).tendsto_at x).comp (tendsto_add_atTop_nat 1)) ?_
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp (uniform hs (k+1)) _ (half_pos hε)]
    with n hn
  rw [Function.comp_apply, level, dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (contraction (width_pos _ _) (continuous_limit hs _)
    (continuous_level _ _ _) fun y _ => by simpa only [Real.dist_eq] using (hn y).le)
    (half_lt_self hε)

private theorem lower (ha : 0 < a) (hf : Continuous f) {x c : ℝ}
    (h : ∀ y ∈ Icc (x-a) x, c ≤ f y) : c ≤ mean a f x :=
  (mean_const ha c x).symm.trans_le (monotone ha continuous_const hf h)

private theorem upper (ha : 0 < a) (hf : Continuous f) {x c : ℝ}
    (h : ∀ y ∈ Icc (x-a) x, f y ≤ c) : mean a f x ≤ c :=
  (monotone ha hf continuous_const h).trans_eq (mean_const ha c x)

theorem bounds (hs : 1 < s) (k n : ℕ) (x : ℝ) :
    0 ≤ level s k n x ∧ level s k n x ≤ height s ∧
      height s - |x| - tail s k ≤ level s k n x ∧
      (height s + tail s k < |x| → level s k n x = 0) := by
  induction n generalizing k x with
  | zero =>
    rw [level, tent]
    have ht := tail_nonneg s k
    exact ⟨le_max_right _ _, max_le (sub_le_self _ (abs_nonneg _)) (height_pos s).le,
      (sub_le_self _ ht).trans (le_max_left _ _), fun h => max_eq_right (by linarith)⟩
  | succ n ih =>
    have h := width_pos s k
    have hc := continuous_level s (k+1) n
    have ha (y) (hy : y ∈ Icc (x - width s k) x) : |x - y| ≤ width s k := by
      rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
      linarith [hy.1]
    rw [level]
    have h₀ := lower (x := x) h hc (c := 0) fun y _ => (ih _ y).1
    refine ⟨h₀, upper h hc fun y _ => (ih _ y).2.1, lower h hc ?_, fun hx =>
      le_antisymm (upper h hc ?_) h₀⟩
    · intro y hy
      refine le_trans ?_ (ih _ y).2.2.1
      rw [tail_step hs k]
      have ht : |y| - |x| ≤ width s k :=
        (abs_sub_abs_le_abs_sub y x).trans (by rw [abs_sub_comm]; exact ha y hy)
      linarith
    · intro y hy
      apply le_of_eq
      apply (ih _ y).2.2.2
      rw [tail_step hs k] at hx
      linarith [(abs_sub_abs_le_abs_sub x y).trans (ha y hy)]

theorem limit_bounds (hs : 1 < s) (k : ℕ) (x : ℝ) :
    0 ≤ limit s k x ∧ limit s k x ≤ height s ∧
      height s - |x| - tail s k ≤ limit s k x ∧
      (height s + tail s k < |x| → limit s k x = 0) := by
  have h := (uniform hs k).tendsto_at x
  exact ⟨ge_of_tendsto' h (fun n => (bounds hs k n x).1),
    le_of_tendsto' h (fun n => (bounds hs k n x).2.1),
    ge_of_tendsto' h (fun n => (bounds hs k n x).2.2.1),
    fun hx => tendsto_nhds_unique h (tendsto_const_nhds.congr fun n =>
      ((bounds hs k n x).2.2.2 hx).symm)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
end

/-!
## Compactly supported Gevrey probability profiles of every order above one

Each derivative removes one averaging interval and leaves a difference
of two translates of the next tail. The product of the reciprocal
widths is exactly a power of the rising factorial.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey

open MeasureTheory Set
open scoped ContDiff

variable {s : ℝ}

theorem derivative_limit (hs : 1 < s) (k : ℕ) :
    deriv (limit s k) = fun x => (width s k)⁻¹ *
      (limit s (k+1) x - limit s (k+1) (x - width s k)) := by
  rw [limit_step hs k]
  exact funext fun x => (derivative_mean (continuous_limit hs _) _ x).deriv

theorem smooth (hs : 1 < s) (k : ℕ) : ContDiff ℝ ∞ (limit s k) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing k with
  | zero => simpa only [Nat.cast_zero, contDiff_zero] using continuous_limit hs k
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv, derivative_limit hs]
    refine ⟨?_, by simp, contDiff_const.mul
      ((ih _).sub ((ih _).comp (contDiff_id.sub contDiff_const)))⟩
    rw [limit_step hs k]
    exact fun x => (derivative_mean (continuous_limit hs _) _ x).differentiableAt

def estimate (s : ℝ) (k n : ℕ) :=
  2 ^ n * ((k+1).ascFactorial n : ℝ)^s * height s

theorem estimate_step (s : ℝ) (k n : ℕ) :
    estimate s k (n+1) = (width s k)⁻¹ * (estimate s (k+1) n + estimate s (k+1) n) := by
  have he : (k+1).ascFactorial (n+1) = (k+1) * (k+1+1).ascFactorial n := by
    rw [Nat.succ_ascFactorial, Nat.ascFactorial_succ]
  rw [estimate, estimate, width, inv_inv, he, Nat.cast_mul, Real.mul_rpow (by positivity)
    (by positivity), pow_succ]
  ring

theorem jet (hs : 1 < s) (k n : ℕ) (x : ℝ) :
    |iteratedDeriv n (limit s k) x| ≤ estimate s k n := by
  induction n generalizing k x with
  | zero =>
    obtain ⟨hl,hu,_⟩ := limit_bounds hs k x
    simpa only [estimate, iteratedDeriv_zero, abs_of_nonneg hl, pow_zero,
      Nat.ascFactorial_zero, Nat.cast_one, Real.one_rpow, one_mul] using hu
  | succ n ih =>
    have hc : ContDiff ℝ n (limit s (k+1)) := contDiff_infty.mp (smooth hs _) n
    have hd : ContDiff ℝ n (fun t => limit s (k+1) (t - width s k)) :=
      hc.comp (contDiff_id.sub contDiff_const)
    rw [iteratedDeriv_succ', derivative_limit hs,
      iteratedDeriv_const_mul_field _ (fun t => limit s (k+1) t - limit s (k+1) (t - width s k)),
      iteratedDeriv_fun_sub hc.contDiffAt hd.contDiffAt, iteratedDeriv_comp_sub_const,
      estimate_step, abs_mul, abs_of_pos (inv_pos.mpr (width_pos _ _))]
    exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
      (add_le_add (ih _ _) (ih _ _))) (inv_nonneg.mpr (width_pos _ _).le)

def Profile (s : ℝ) (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ 0 ≤ ρ ∧ (∫ y, ρ y) = 1 ∧
  ∃ C > (0 : ℝ), ∀ n : ℕ, ∀ x, |iteratedDeriv n ρ x| ≤ C * 2 ^ n * (n.factorial : ℝ)^s

theorem exists_profile (hs : 1 < s) : ∃ ρ, Profile s ρ := by
  let R := height s + tail s 0
  have hc : HasCompactSupport (limit s 0) := by
    refine (isCompact_Icc (a := -R) (b := R)).of_isClosed_subset (isClosed_tsupport _)
      (closure_minimal ?_ isClosed_Icc)
    intro x hx
    exact abs_le.mp (le_of_not_gt fun h => hx ((limit_bounds hs 0 x).2.2.2 h))
  have hn : 0 ≤ limit s 0 := fun x => (limit_bounds hs _ x).1
  have hp : limit s 0 0 ≠ 0 := by
    have h := (limit_bounds hs 0 0).2.2.1
    rw [height, abs_zero] at h
    linarith
  let M := ∫ y, limit s 0 y
  have hm : 0 < M := (continuous_limit hs 0).integral_pos_of_hasCompactSupport_nonneg_ne_zero
    hc hn hp
  refine ⟨fun x => M⁻¹ * limit s 0 x, contDiff_const.mul (smooth hs _),
    hc.mul_left, fun x => mul_nonneg (inv_nonneg.mpr hm.le) (hn x), ?_,
    M⁻¹ * height s, mul_pos (inv_pos.mpr hm) (height_pos s), ?_⟩
  · rw [integral_const_mul]
    exact inv_mul_cancel₀ hm.ne'
  · intro n x
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hm)]
    refine (mul_le_mul_of_nonneg_left (jet hs 0 n x) (inv_nonneg.mpr hm.le)).trans_eq ?_
    rw [estimate, Nat.one_ascFactorial]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Gevrey
end
