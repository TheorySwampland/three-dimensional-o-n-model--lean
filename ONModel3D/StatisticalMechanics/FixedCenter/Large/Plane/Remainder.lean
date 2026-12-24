module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! Expansion of an integral in a small complex source on a compact space, with
remainders uniform in the source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory Filter
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {G y : X → ℂ}

theorem integral_exp_remainder (hG : Continuous G) (hy : Continuous y) (hn : ∀ x, ‖y x‖ ≤ 1)
    {n : ℕ} (h0 : 0 < n) :
    ∃ A : ℝ, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      ‖(∫ x, G x * Complex.exp (s * y x) ∂μ) -
        ∑ m ∈ Finset.range n, (s:ℂ)^m * ((m.factorial : ℂ)⁻¹ * ∫ x, G x * y x ^ m ∂μ)‖ ≤
          A * s^n := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  refine ⟨B * 2 * μ.real Set.univ,fun s h0s hs => ?_⟩
  have hi {K : X → ℂ} (hK : Continuous K) : Integrable K μ :=
    hK.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hterm (m : ℕ) : Continuous (fun x => (s:ℂ)^m * ((m.factorial : ℂ)⁻¹ * (G x * y x ^ m))) :=
    continuous_const.mul (continuous_const.mul (hG.mul (hy.pow m)))
  have he : (∫ x, G x * Complex.exp (s * y x) ∂μ) -
      ∑ m ∈ Finset.range n, (s:ℂ)^m * ((m.factorial : ℂ)⁻¹ * ∫ x, G x * y x ^ m ∂μ) =
        ∫ x, G x * (Complex.exp (s * y x) -
          ∑ m ∈ Finset.range n, ((s:ℂ) * y x)^m / m.factorial) ∂μ := by
    simp only [← integral_const_mul]
    have hf : Continuous (fun x => G x * Complex.exp (s * y x)) :=
      hG.mul ((continuous_const.mul hy).cexp)
    have hg : Continuous (fun x => ∑ m ∈ Finset.range n,
        (s:ℂ)^m * ((m.factorial : ℂ)⁻¹ * (G x * y x ^ m))) :=
      continuous_finsetSum _ fun m _ => hterm m
    rw [← integral_finsetSum _ fun m _ => hi (hterm m), ← integral_sub (hi hf) (hi hg)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [mul_sub, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
    rw [mul_pow, div_eq_mul_inv]
    ring
  rw [he]
  have hB0 (x : X) : 0 ≤ B := (norm_nonneg _).trans (hB x (Set.mem_univ x))
  refine (norm_integral_le_of_norm_le_const (C := B * (2 * s^n)) (ae_of_all _ fun x => ?_)).trans
    (le_of_eq (by ring))
  have hz : ‖(s:ℂ) * y x‖ ≤ s := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0s]
    exact mul_le_of_le_one_right h0s (hn x)
  have hb := Complex.exp_bound (hz.trans hs) h0
  rw [norm_mul]
  refine mul_le_mul (hB x (Set.mem_univ x)) (hb.trans ?_) (norm_nonneg _) (hB0 x)
  have hf : ((n.succ : ℝ) * (n.factorial * n : ℝ)⁻¹) ≤ 2 := by
    have h1 : (1:ℝ) ≤ n := Nat.one_le_cast.mpr h0
    have h2 : (1:ℝ) ≤ n.factorial := Nat.one_le_cast.mpr n.factorial_pos
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), Nat.cast_succ]
    nlinarith only [h1, h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  calc
    _ ≤ s^n * 2 := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz n) hf (by positivity)
      (pow_nonneg h0s n)
    _ = _ := mul_comm _ _

/-- The leading coefficient when all lower coefficients vanish. -/
theorem tendsto_leading (hG : Continuous G) (hy : Continuous y) (hn : ∀ x, ‖y x‖ ≤ 1) (n : ℕ)
    (hz : ∀ m < n, (∫ x, G x * y x ^ m ∂μ) = 0) :
    Tendsto (fun s : ℝ => (∫ x, G x * Complex.exp (s * y x) ∂μ) / (s:ℂ)^n) (𝓝[>] 0)
      (𝓝 ((n.factorial : ℂ)⁻¹ * ∫ x, G x * y x ^ n ∂μ)) := by
  obtain ⟨A,hA⟩ := integral_exp_remainder (μ := μ) hG hy hn n.succ_pos
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have ht : Tendsto (fun s : ℝ => A * s) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_id.const_mul A).mono_left (nhdsWithin_le_nhds (a := (0:ℝ)))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  have h := hA s hs.1.le hs.2
  rw [Finset.sum_range_succ, Finset.sum_eq_zero fun m hm => by
    rw [hz m (Finset.mem_range.mp hm), mul_zero, mul_zero], zero_add] at h
  have hs0 : (s:ℂ)^n ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hs.1.ne')
  have hsn : 0 < s^n := pow_pos hs.1 n
  refine le_of_mul_le_mul_right ?_ hsn
  calc
    _ = ‖((∫ x, G x * Complex.exp (s * y x) ∂μ) / (s:ℂ)^n -
        (n.factorial : ℂ)⁻¹ * ∫ x, G x * y x ^ n ∂μ) * (s:ℂ)^n‖ := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    _ ≤ _ := by
      rw [sub_mul, div_mul_cancel₀ _ hs0, mul_comm _ ((s:ℂ)^n)]
      refine h.trans_eq ?_
      rw [pow_succ]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
