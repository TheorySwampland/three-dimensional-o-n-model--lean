module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Second moments of indicator samples in longitudinal-zero/proof.md,
lines 33 and 108–112. Each fixed smooth approximation has its own limit
and its own threshold for the mean-square error estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse

open MeasureTheory Filter
open scoped Topology

private theorem tendsto_of_approx {a c d : ℕ → ℝ} {b : ℕ → ℕ → ℝ} {C : ℝ}
    (hd : Tendsto d atTop (𝓝 0))
    (herr : ∀ l, ∀ᶠ n in atTop, dist (a n) (b l n) ≤ d l)
    (hlim : ∀ l, Tendsto (b l) atTop (𝓝 (c l))) (hc : Tendsto c atTop (𝓝 C)) :
    Tendsto a atTop (𝓝 C) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hout : Tendsto (fun l => d l + dist (c l) C) atTop (𝓝 0) := by
    simpa only [dist_self, add_zero] using hd.add (hc.dist (tendsto_const_nhds (x := C)))
  obtain ⟨l, hl⟩ := (hout.eventually (gt_mem_nhds hε)).exists
  have hin : Tendsto (fun n => d l + dist (b l n) C) atTop (𝓝 (d l + dist (c l) C)) :=
    ((hlim l).dist tendsto_const_nhds).const_add (d l)
  filter_upwards [herr l, hin.eventually (gt_mem_nhds hl)] with n hn he
  exact (dist_triangle (a n) (b l n) C).trans_lt ((add_le_add hn le_rfl).trans_lt he)

variable {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

private theorem dist_sqrt_integral_sq {f g : Ω → ℝ} (hf : Continuous f) (hg : Continuous g) :
    dist (Real.sqrt (∫ x, f x ^ 2 ∂μ)) (Real.sqrt (∫ x, g x ^ 2 ∂μ)) ≤
      Real.sqrt (∫ x, (f x - g x)^2 ∂μ) := by
  have hs {u : Ω → ℝ} (hu : MemLp u 2 μ) :
      lpNorm u 2 μ = Real.sqrt (∫ x, u x ^ 2 ∂μ) := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
      hu.aestronglyMeasurable]
    norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
    rw [← Real.sqrt_eq_rpow]
  have hF : MemLp f 2 μ := hf.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hG : MemLp g 2 μ := hg.memLp_of_hasCompactSupport (.of_compactSpace _)
  have h : dist (lpNorm f 2 μ) (lpNorm g 2 μ) ≤ lpNorm (f - g) 2 μ := by
    rw [Real.dist_eq, abs_sub_le_iff, sub_le_iff_le_add', sub_le_iff_le_add']
    exact ⟨lpNorm_le_lpNorm_add_lpNorm_sub' hG (by norm_num),
      lpNorm_le_lpNorm_add_lpNorm_sub hF (by norm_num)⟩
  rw [hs hF, hs hG, hs (hF.sub hG)] at h
  exact h

theorem tendsto_integral_sq_of_approx {A : ℕ → Ω → ℝ} {B : ℕ → ℕ → Ω → ℝ}
    {d c : ℕ → ℝ} {C : ℝ} (hA : ∀ n, Continuous (A n))
    (hB : ∀ l n, Continuous (B l n)) (hd : Tendsto d atTop (𝓝 0))
    (herr : ∀ l, ∀ᶠ n in atTop, (∫ x, (A n x - B l n x)^2 ∂μ) ≤ d l)
    (hlim : ∀ l, Tendsto (fun n => ∫ x, B l n x ^ 2 ∂μ) atTop (𝓝 (c l)))
    (hc : Tendsto c atTop (𝓝 C)) :
    Tendsto (fun n => ∫ x, A n x ^ 2 ∂μ) atTop (𝓝 C) := by
  have hC : 0 ≤ C := ge_of_tendsto' hc fun l =>
    ge_of_tendsto' (hlim l) fun _ => integral_nonneg fun _ => sq_nonneg _
  have hd' : Tendsto (fun l => Real.sqrt (d l)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using hd.sqrt
  have ht : Tendsto (fun n => Real.sqrt (∫ x, A n x ^ 2 ∂μ)) atTop (𝓝 (Real.sqrt C)) := by
    refine tendsto_of_approx (b := fun l n => Real.sqrt (∫ x, B l n x ^ 2 ∂μ))
      hd' ?_ (fun l => (hlim l).sqrt) hc.sqrt
    intro l
    filter_upwards [herr l] with n hn
    exact (dist_sqrt_integral_sq μ (hA n) (hB l n)).trans (Real.sqrt_le_sqrt hn)
  have ht' := ht.pow 2
  rw [Real.sq_sqrt hC] at ht'
  exact ht'.congr fun n => Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
