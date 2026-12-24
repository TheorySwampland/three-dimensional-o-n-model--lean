module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Iterating a contraction between two powers of the parameter,
uniform-phase-diagram/center/decay.md, lines 48–59. A coefficient smaller
than the exponent gives a decay faster than the reciprocal logarithm. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Iterate

open Filter
open scoped Topology

variable {f : ℝ → ℝ} {ρ b C δ K : ℝ}

private theorem step (hb : 0 < b)
    (h : ∀ t, 0 < t → t ≤ 1 → f t ≤ ρ * f (t^b) + C * t^δ) {s : ℝ} (hs : 0 ≤ s) :
    s * f (Real.exp (-s)) ≤
      ρ / b * (b * s * f (Real.exp (-(b * s)))) + s * (C * Real.exp (-(δ * s))) := by
  have he (x : ℝ) : Real.exp (-s) ^ x = Real.exp (-(x * s)) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_left
    (h (Real.exp (-s)) (Real.exp_pos _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs))) hs
  rw [he, he] at hh
  refine hh.trans_eq ?_
  field_simp

theorem tendsto_mul (hb : 0 < b) (hb1 : b < 1) (hρ : 0 ≤ ρ) (hρb : ρ < b) (hδ : 0 < δ)
    (h0 : ∀ t, 0 < t → t ≤ 1 → 0 ≤ f t) (hK : ∀ t, 0 < t → t ≤ 1 → f t ≤ K)
    (h : ∀ t, 0 < t → t ≤ 1 → f t ≤ ρ * f (t^b) + C * t^δ) :
    Tendsto (fun s : ℝ => s * f (Real.exp (-s))) atTop (𝓝 0) := by
  let H (s : ℝ) := s * f (Real.exp (-s))
  let g (s : ℝ) := s * (C * Real.exp (-(δ * s)))
  let r := ρ / b
  have hr0 : 0 ≤ r := div_nonneg hρ hb.le
  have hr1 : r < 1 := (div_lt_one hb).mpr hρb
  have hu (s : ℝ) (hs : 0 ≤ s) : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have hH0 (s : ℝ) (hs : 0 ≤ s) : 0 ≤ H s := mul_nonneg hs (h0 _ (Real.exp_pos _) (hu s hs))
  have hstep (s : ℝ) (hs : 0 ≤ s) : H s ≤ r * H (b * s) + g s := step hb h hs
  have hg : Tendsto g atTop (𝓝 0) := by
    have hh := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
      (tendsto_id.const_mul_atTop hδ)).const_mul (C / δ)
    rw [mul_zero] at hh
    refine hh.congr fun s => ?_
    simp only [Function.comp_apply, id_eq, pow_one, g]
    field_simp
  have hgc : Continuous g := by
    unfold g
    fun_prop
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ s, 0 ≤ s → g s ≤ B := by
    obtain ⟨S, hS⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds zero_lt_one))
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := S)).bddAbove_image hgc.continuousOn
    refine ⟨max B 1, zero_le_one.trans (le_max_right _ _), fun s hs => ?_⟩
    rcases le_total s S with h | h
    · exact (hB ⟨s, ⟨hs, h⟩, rfl⟩).trans (le_max_left _ _)
    · exact (hS s h).le.trans (le_max_right _ _)
  let A := max K (B / (1 - r))
  have hr' : 0 < 1 - r := sub_pos.mpr hr1
  have hK0 : 0 ≤ K := (h0 1 one_pos le_rfl).trans (hK 1 one_pos le_rfl)
  have hA0 : 0 ≤ A := hK0.trans (le_max_left _ _)
  have hAB : r * A + B ≤ A := by
    have hh := (div_le_iff₀ hr').mp (le_max_right K (B / (1 - r)))
    change B ≤ A * (1 - r) at hh
    linarith only [hh]
  have hbpos (n : ℕ) : 0 < (b⁻¹)^n := pow_pos (inv_pos.mpr hb) n
  have hback {n : ℕ} {s x : ℝ} : b * s ≤ (b⁻¹)^n * x ↔ s ≤ (b⁻¹)^(n+1) * x := by
    rw [pow_succ', mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hb, mul_comm]
  have hback' {n : ℕ} {s x : ℝ} : (b⁻¹)^n * x ≤ b * s ↔ (b⁻¹)^(n+1) * x ≤ s := by
    rw [pow_succ', mul_assoc, ← div_eq_inv_mul, div_le_iff₀ hb, mul_comm s]
  have hbound (n : ℕ) : ∀ s, 0 ≤ s → s ≤ (b⁻¹)^n * 1 → H s ≤ A := by
    induction n with
    | zero =>
      intro s hs h1
      rw [pow_zero, one_mul] at h1
      have hh : H s ≤ 1 * K := mul_le_mul h1 (hK _ (Real.exp_pos _) (hu s hs))
        (h0 _ (Real.exp_pos _) (hu s hs)) zero_le_one
      exact hh.trans ((one_mul K).trans_le (le_max_left _ _))
    | succ n ih =>
      intro s hs h1
      have hh := ih (b * s) (mul_nonneg hb.le hs) (hback.mpr h1)
      exact (hstep s hs).trans ((add_le_add (mul_le_mul_of_nonneg_left hh hr0)
        (hB s hs)).trans hAB)
  have hb2 : 1 < b⁻¹ := (one_lt_inv₀ hb).mpr hb1
  have hall (s : ℝ) (hs : 0 ≤ s) : H s ≤ A := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt s hb2
    exact hbound n s hs (by rw [mul_one]; exact hn.le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε / 2 * (1 - r) := mul_pos (half_pos hε) hr'
  obtain ⟨S, hS⟩ := eventually_atTop.mp (hg.eventually (gt_mem_nhds hε'))
  let S' := max S 0
  have hfar (n : ℕ) : ∀ s, (b⁻¹)^n * S' ≤ s → H s ≤ r^n * A + ε / 2 := by
    induction n with
    | zero =>
      intro s hs
      rw [pow_zero, one_mul] at hs
      rw [pow_zero, one_mul]
      exact (hall s ((le_max_right _ _).trans hs)).trans
        (le_add_of_nonneg_right (half_pos hε).le)
    | succ n ih =>
      intro s hs
      have h1 : S' ≤ s := (le_mul_of_one_le_left (le_max_right _ _)
        (one_le_pow₀ hb2.le)).trans hs
      have hh := ih (b * s) (hback'.mpr hs)
      have hh' := mul_le_mul_of_nonneg_left hh hr0
      have hg' := (hS s ((le_max_left _ _).trans h1)).le
      refine (hstep s ((le_max_right _ _).trans h1)).trans ?_
      rw [pow_succ']
      linarith only [hh', hg']
  obtain ⟨n, hn⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const A).eventually
    (gt_mem_nhds (by rw [zero_mul]; exact half_pos hε))).exists
  refine ⟨(b⁻¹)^n * S', fun s hs => ?_⟩
  have hs0 : 0 ≤ s := (mul_nonneg (hbpos n).le (le_max_right _ _)).trans hs
  rw [Real.dist_eq, sub_zero]
  change |H s| < ε
  rw [abs_of_nonneg (hH0 s hs0)]
  linarith only [hfar n s hs, hn]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Iterate
