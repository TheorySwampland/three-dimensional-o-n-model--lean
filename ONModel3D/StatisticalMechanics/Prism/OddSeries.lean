module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.Ring

/-! Odd entire series of exponential type and recovery of their
coefficients from real arguments, prism/sampling.md, lines 64–70 and 95–99. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter
open scoped Topology

def oddSeries (a : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial : ℂ) * a k

variable {a b : ℕ → ℂ} {C R C' R' : ℝ}

private theorem odd_injective : Function.Injective (fun k : ℕ => 2*k+1) := by
  intro i j h
  dsimp only at h
  omega

private theorem summable_majorant (C R M : ℝ) :
    Summable (fun k : ℕ => C * ((R*M)^(2*k+1) / ((2*k+1).factorial : ℝ))) :=
  ((NormedSpace.expSeries_div_summable (R*M)).mul_left C).comp_injective odd_injective

private theorem norm_oddTerm_le (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ha : ∀ k, ‖a k‖ ≤ C * R^(2*k+1)) (k : ℕ) {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖(-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial : ℂ) * a k‖ ≤
      C * ((R*M)^(2*k+1) / ((2*k+1).factorial : ℝ)) := by
  simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left (ha k) (by positivity)).trans ?_
  calc
    _ = C * ((R*‖z‖)^(2*k+1) / ((2*k+1).factorial : ℝ)) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz hR) _)
      (Nat.cast_nonneg _)) hC

theorem summable_oddSeries (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ha : ∀ k, ‖a k‖ ≤ C * R^(2*k+1)) (z : ℂ) :
    Summable (fun k : ℕ => (-1 : ℂ)^k * z^(2*k+1) / ((2*k+1).factorial : ℂ) * a k) :=
  .of_norm_bounded (summable_majorant C R ‖z‖)
    (fun k => norm_oddTerm_le hC hR ha k le_rfl)

theorem norm_oddSeries_le (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ha : ∀ k, ‖a k‖ ≤ C * R^(2*k+1)) (z : ℂ) :
    ‖oddSeries a z‖ ≤ C * Real.exp (R * ‖z‖) := by
  have hs := (summable_oddSeries hC hR ha z).norm
  have he := (NormedSpace.expSeries_div_hasSum_exp (R * ‖z‖)).mul_left C
  rw [← Real.exp_eq_exp_ℝ] at he
  refine (norm_tsum_le_tsum_norm hs).trans (le_trans ?_ he.tsum_eq.le)
  exact hs.tsum_le_tsum_of_inj _ odd_injective (fun _ _ => by positivity)
    (fun k => norm_oddTerm_le hC hR ha k le_rfl) he.summable

theorem differentiable_oddSeries (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ha : ∀ k, ‖a k‖ ≤ C * R^(2*k+1)) : Differentiable ℂ (oddSeries a) := by
  intro z
  let M := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) M := by simp [Metric.mem_ball, M]
  have hd (k : ℕ) : DifferentiableOn ℂ
      (fun w : ℂ => (-1 : ℂ)^k * w^(2*k+1) / ((2*k+1).factorial : ℂ) * a k)
      (Metric.ball (0 : ℂ) M) := by fun_prop
  refine (Complex.differentiableOn_tsum_of_summable_norm (summable_majorant C R M)
    hd Metric.isOpen_ball ?_).differentiableAt (Metric.isOpen_ball.mem_nhds hz)
  exact fun k w hw => norm_oddTerm_le hC hR ha k (by simpa using (Metric.mem_ball.mp hw).le)

private theorem coeff_zero_of_sum_zero {d : ℕ → ℂ}
    (h : ∀ t : ℝ, 0 < t → HasSum (fun n => ((t : ℂ)^2)^n • d n) 0)
    (k : ℕ) : d k = 0 := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ht (t : ℝ) (hp : 0 < t) : HasSum (fun n => ((t : ℂ)^2)^n • d (n+k)) 0 := by
      obtain ⟨v, hv, hs⟩ := (h t hp).exists_hasSum_smul_of_apply_eq_zero ih
      have hn : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
      rwa [(smul_eq_zero.mp hv).resolve_left (pow_ne_zero _ (pow_ne_zero _ hn))] at hs
    have hb : Summable (fun n => ‖d (n+k)‖) := by
      simpa only [Complex.ofReal_one, one_pow, one_smul] using (ht 1 zero_lt_one).summable.norm
    have hl : Tendsto (fun t : ℝ => ∑' n, ((t : ℂ)^2)^n • d (n+k)) (𝓝[>] 0)
        (𝓝 (∑' n, (0 : ℂ)^n • d (n+k))) := by
      refine tendsto_tsum_of_dominated_convergence
        (f := fun t : ℝ => fun n => ((t : ℂ)^2)^n • d (n+k))
        (g := fun n => (0 : ℂ)^n • d (n+k)) hb ?_ ?_
      · intro n
        have h0 : Tendsto (fun t : ℝ => (t : ℂ)^2) (𝓝[>] 0) (𝓝 0) := by
          have hc : Continuous (fun t : ℝ => (t : ℂ)^2) := Complex.continuous_ofReal.pow 2
          simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
        exact (h0.pow n).smul tendsto_const_nhds
      · filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
          with t (h₀ : 0 < t) (h₁ : t < 1) n
        rw [norm_smul, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg h₀.le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ h₀.le h₁.le))
    rw [(HasSum.hasSum_at_zero (𝕜 := ℂ) (fun n => d (n+k))).tsum_eq, zero_add] at hl
    refine tendsto_nhds_unique_of_eventuallyEq hl tendsto_const_nhds ?_
    filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
    exact (ht t hp).tsum_eq

theorem eq_of_oddSeries_eq (hC : 0 ≤ C) (hR : 0 ≤ R)
    (ha : ∀ k, ‖a k‖ ≤ C * R^(2*k+1)) (hC' : 0 ≤ C') (hR' : 0 ≤ R')
    (hb : ∀ k, ‖b k‖ ≤ C' * R'^(2*k+1))
    (he : ∀ t : ℝ, oddSeries a t = oddSeries b t) : a = b := by
  let d (n : ℕ) := (-1 : ℂ)^n / ((2*n+1).factorial : ℂ) * (a n - b n)
  have h (t : ℝ) (hp : 0 < t) : HasSum (fun n => ((t : ℂ)^2)^n • d n) 0 := by
    have hs := ((summable_oddSeries hC hR ha t).hasSum.sub
      (summable_oddSeries hC' hR' hb t).hasSum).div_const (t : ℂ)
    unfold oddSeries at he
    rw [he, sub_self, zero_div] at hs
    refine hs.congr_fun fun n => ?_
    rw [smul_eq_mul, ← pow_mul, eq_div_iff (Complex.ofReal_ne_zero.mpr hp.ne')]
    simp only [d, pow_succ (t : ℂ) (2*n)]
    ring
  funext k
  have hn : ((2*k+1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_pos _).ne'
  exact sub_eq_zero.mp ((mul_eq_zero.mp (coeff_zero_of_sum_zero h k)).resolve_left
    (div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero)) hn))

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
end
