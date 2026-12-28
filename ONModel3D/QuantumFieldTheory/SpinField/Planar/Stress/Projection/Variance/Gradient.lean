module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Row
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A weighted line of differences

The normal component of the line step is prescribed, but its tangent
component is arbitrary. Lags zero and one cost the ordinary variance.
The higher lags are controlled by reflected second differences.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
    {F G : Configuration S → ℝ} {N p : ℕ} {n : Normal}

def weighted (a : Site) (N : ℕ) (q : ℕ → ℝ) (F : Configuration S → ℝ) :
    Configuration S → ℝ :=
  ∑ i ∈ range N, shift (i • a) (q i • F)

theorem weighted_lag (hμ : IsReflectionPositiveState μ) (a : Site)
    (hF : MemLp F 2 μ) (N : ℕ) (q : ℕ → ℝ) :
    variance (weighted a N q F) μ ≤
      2 * (∑ k ∈ range N, |covariance F (shift (k • a) F) μ|) * ∑ i ∈ range N, q i ^ 2 := by
  let b (i k : ℕ) := |covariance F (shift (k • a) F) μ| * q i ^ 2
  have hh (i j k : ℕ) : 2 * covariance (q i • F) (shift (k • a) (q j • F)) μ ≤
      b i k + b j k := by
    rw [shift_smul, covariance_smul_left, covariance_smul_right]
    let c := covariance F (shift (k • a) F) μ
    calc
      _ ≤ 2 * |q i * (q j * c)| := mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two
      _ = |c| * (2 * |q i| * |q j|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ |c| * (q i ^ 2 + q j ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have he := sq_nonneg (|q i| - |q j|)
        rw [sub_sq, sq_abs, sq_abs] at he
        linarith only [he]
      _ = _ := mul_add _ _ _
  refine (line_quadratic hμ a (fun i => q i • F) (fun i => hF.const_smul _)
    b (fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
    (fun _ _ _ _ _ => hh _ _ _) N).trans_eq ?_
  simp only [b, ← sum_mul, ← mul_sum, mul_assoc]

private theorem total_lag (hμ : IsReflectionPositiveState μ) (a : Site)
    (hF : MemLp F 2 μ) (N : ℕ)
    (h : (∑ k ∈ range N, |covariance F (shift ((k+2) • a) F) μ|) ≤
      2 * variance F μ) :
    (∑ k ∈ range N, |covariance F (shift (k • a) F) μ|) ≤ 4 * variance F μ := by
  let b (k : ℕ) := |covariance F (shift (k • a) F) μ|
  have hb (k : ℕ) : b k ≤ variance F μ := by
    have he := Real.abs_le_sqrt (covariance_sq_le hF (mem_shift hμ (k • a) hF))
    rwa [var_shift hμ _ hF, Real.sqrt_mul_self (variance_nonneg _ _)] at he
  refine (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_add_right N 2))
    (f := b) (fun _ _ _ => abs_nonneg _)).trans ?_
  rw [sum_range_succ', sum_range_succ']
  change (∑ k ∈ range N, b (k+2)) + b 1 + b 0 ≤ _
  change (∑ k ∈ range N, b (k+2)) ≤ _ at h
  linarith only [h, hb 0, hb 1]

theorem weighted_gradient (hμ : IsReflectionPositiveState μ)
    (hs : Slab μ n p F) {a : Site} (ha : |n.ht a| = 2 * (p : ℤ)) (N : ℕ) (q : ℕ → ℝ) :
    variance (incr (p • n.v) (weighted a N q F)) μ ≤
      32 * variance F μ * ∑ i ∈ range N, q i ^ 2 := by
  have he : incr (p • n.v) (weighted a N q F) = weighted a N q (incr (p • n.v) F) := by
    unfold weighted
    simp only [incr, shift_sum, ← sum_sub_distrib, shift_smul, smul_sub, shift_sub]
    exact sum_congr rfl fun i _ => by rw [shift_comm]
  rw [he]
  have hm := mem_incr hμ (p • n.v) hs.mem
  refine (weighted_lag hμ a hm N q).trans (mul_le_mul_of_nonneg_right ?_
    (sum_nonneg fun _ _ => sq_nonneg _))
  have hu := total_lag hμ a hm N (hs.sum_abs_lag hμ ha N)
  linarith only [hu, var_incr_le hμ (p • n.v) hs.mem]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial
end
