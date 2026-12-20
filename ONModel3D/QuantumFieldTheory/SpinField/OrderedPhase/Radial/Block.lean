module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.BlockLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two-component block magnetization of continuity/small.md, line 98,
and embedding/association/longitudinal.md, lines 116–126. At a fixed inner
radius the sum of the two squares has zero limiting cross covariance.
The fourth moments control both centered terms uniformly in the outer radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Filter MeasureTheory ProbabilityTheory Longitudinal
open StatisticalMechanics (shift continuous_shift)
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {X Y : SpinConfiguration N → ℝ} {m : ℝ}

theorem zeroCross_windowMean_pair (hr : IsReflectionPositiveState μ)
    (hX : Continuous X) (hY : Continuous Y) (hx : MemLp X 2 μ)
    (hp : ∀ u v : Site, ZeroCross μ
      (((X ∘ shift u) * (X ∘ shift v)) + ((Y ∘ shift u) * (Y ∘ shift v))) X)
    (b : ℕ) : ZeroCross μ (windowMean b X ^ 2 + windowMean b Y ^ 2) X := by
  let F (U : SpinConfiguration N → ℝ) (p : Site × Site) := (U ∘ shift p.1) * (U ∘ shift p.2)
  have hc {U : SpinConfiguration N → ℝ} (h : Continuous U) (p : Site × Site) :
      Continuous (F U p) :=
    (h.comp (continuous_shift p.1)).mul (h.comp (continuous_shift p.2))
  have hi (p : Site × Site) : MemLp (F X p + F Y p) 2 μ :=
    ((hc hX p).add (hc hY p)).memLp_of_hasCompactSupport (.of_compactSpace _)
  have h := ZeroCross.sum hr (box b ×ˢ box b) (fun p => F X p + F Y p)
    (fun p _ => hi p) hx (fun p _ => hp p.1 p.2)
  simp only [Finset.sum_product, Finset.sum_add_distrib] at h
  unfold windowMean
  rw [smul_pow, smul_pow, ← smul_add, sq (windowSum b X), sq (windowSum b Y),
    windowSum, windowSum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  exact h.smul _

private theorem exists_transverse_sq_bound (hr : IsReflectionPositiveState μ)
    (hY : Continuous Y) (hx : IsLocalL2 μ (Metric.closedBall 0 (0 : ℕ)) X)
    (hy : IsLocalL2 μ (Metric.closedBall 0 (0 : ℕ)) Y)
    {K : ℝ} (hK : 0 < K) (hfour : ∀ b : ℕ, 1 ≤ b →
      (∫ σ, (windowMean b Y σ)^4 ∂μ) ≤ K / (b : ℝ)^2) :
    ∃ C : ℝ, ∀ b : ℕ, 1 ≤ b → ∀ R : ℕ, 1 ≤ R →
      |windowCov μ R (windowMean b Y ^ 2) X| ≤ Real.sqrt (C / b) := by
  obtain ⟨D, _, H⟩ := exists_windowCov_bound
  refine ⟨D^2 * (2*K) * variance X μ, fun b hb R hR => ?_⟩
  have hw : IsLocalL2 μ (Metric.closedBall 0 b) (windowMean b Y ^ 2) := by
    change IsLocalL2 μ (Metric.closedBall 0 b) (fun σ => (windowMean b Y σ)^2)
    simpa only [windowMean, sub_zero] using isLocalL2_windowMean_sub_sq hY hy b 0
  have hv : variance (windowMean b Y ^ 2) μ ≤ K / (b : ℝ)^2 := by
    refine (variance_le_expectation_sq hw.memLp.aestronglyMeasurable).trans ?_
    simpa only [Pi.pow_apply, ← pow_mul] using hfour b hb
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hb₀ := zero_lt_one.trans_le hb'
  have hu : (1 + (b : ℝ)) * variance (windowMean b Y ^ 2) μ ≤ 2*K / b := by
    refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 1 + (b : ℝ))).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hb₀]
    nlinarith only [mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ K * b)]
  have hh := H hr hw hx R hR
  simp only [Nat.cast_zero, add_zero, mul_one] at hh
  refine hh.trans (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (variance_nonneg _ _), Real.sq_sqrt (variance_nonneg _ _)]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu (sq_nonneg D)) (variance_nonneg X μ)) ?_)
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)

theorem zeroCross_of_pair_products (hr : IsReflectionPositiveState μ)
    (hX : Continuous X) (hY : Continuous Y)
    (hx : IsLocalL2 μ (Metric.closedBall 0 (0 : ℕ)) X)
    (hy : IsLocalL2 μ (Metric.closedBall 0 (0 : ℕ)) Y)
    (hboundX : ∀ σ, |X σ| ≤ 1) (_hboundY : ∀ σ, |Y σ| ≤ 1) (hm : 0 < m)
    (hfourX : ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 1 ≤ b →
      (∫ σ, (windowMean b X σ - m)^4 ∂μ) ≤ K / (b : ℝ)^2)
    (hfourY : ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 1 ≤ b →
      (∫ σ, (windowMean b Y σ)^4 ∂μ) ≤ K / (b : ℝ)^2)
    (hp : ∀ u v : Site, ZeroCross μ
      (((X ∘ shift u) * (X ∘ shift v)) + ((Y ∘ shift u) * (Y ∘ shift v))) X) :
    ZeroCross μ X X := by
  obtain ⟨K, hK, hK'⟩ := hfourX
  obtain ⟨L, hL, hL'⟩ := hfourY
  obtain ⟨C, _, hC⟩ := exists_centered_sq_bound hr hX hx hK hK'
  obtain ⟨D, hD⟩ := exists_transverse_sq_bound hr hY hx hy hL hL'
  have hc : Tendsto (fun b : ℕ => Real.sqrt (C / b) + Real.sqrt (D / b)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).sqrt.add
      (tendsto_const_div_atTop_nhds_zero_nat D).sqrt
  have ht : Tendsto (fun R : ℕ => 2*m * windowCov μ R X X) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b, hb, hs⟩ := ((eventually_ge_atTop 1).and
      (hc.eventually_lt_const (half_pos hε))).exists
    have ha := tendsto_windowCov_average_sub hr hx hx hboundX b
    have hz := zeroCross_windowMean_pair hr hX hY hx.memLp hp b
    unfold ZeroCross at hz
    have hh := hz.sub (ha.const_mul (2*m))
    simp only [mul_zero, sub_zero] at hh
    have hi {U : SpinConfiguration N → ℝ} (h : Continuous U) : MemLp (windowMean b U ^ 2) 2 μ :=
      (((continuous_windowSum h b).const_smul _).pow 2).memLp_of_hasCompactSupport
        (.of_compactSpace _)
    filter_upwards [eventually_ge_atTop 1, Metric.tendsto_nhds.mp hh (ε/2) (half_pos hε)]
      with R hR hs'
    have he := hC b hb R hR
    have hf := hD b hb R hR
    rw [windowCov_mean_sq hr hX] at he
    change dist (windowCov μ R (windowMean b X ^ 2 + windowMean b Y ^ 2) X - 2*m *
      (windowCov μ R (windowMean b X) X - windowCov μ R X X)) 0 < _ at hs'
    rw [windowCov_add_left hr (hi hX) (hi hY) hx.memLp] at hs'
    rw [Real.dist_eq, sub_zero, abs_lt] at hs' ⊢
    rw [abs_le] at he hf
    constructor <;> linarith only [he, hf, hs, hs']
  unfold ZeroCross
  simpa only [mul_div_cancel_left₀ _ (show (2 : ℝ)*m ≠ 0 by positivity), zero_div] using
    ht.div_const (2*m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
end
