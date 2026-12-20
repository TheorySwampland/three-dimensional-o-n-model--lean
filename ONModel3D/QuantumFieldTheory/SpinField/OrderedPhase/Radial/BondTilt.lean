module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Linear
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The two signs of a single-bond tilt in continuity/small.md, lines 62–85.
The fixed-window covariance bound controls the exponential remainder uniformly
in the large box. The perturbation size is fixed before taking the box limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial

open Filter MeasureTheory ProbabilityTheory Longitudinal
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)
open scoped Topology

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {B H V : SpinConfiguration N → ℝ} {r s : ℕ}

omit [IsProbabilityMeasure μ] in
private theorem local_mul {A : Set Site} (hB : IsLocalL2 μ A B) (hH : IsLocalL2 μ A H)
    (hh : ∀ σ, |H σ| ≤ 1) : IsLocalL2 μ A (B * H) := by
  have hm : Measurable (B * H) := hB.measurable.mul hH.measurable
  refine ⟨hm, hB.memLp.of_le hm.aestronglyMeasurable ?_, ?_⟩
  · filter_upwards with σ
    rw [Pi.mul_apply, norm_mul, Real.norm_eq_abs (H σ)]
    exact mul_le_of_le_one_right (norm_nonneg _) (hh σ)
  · exact fun _ _ h => congrArg₂ (· * ·) (hB.dependsOn h) (hH.dependsOn h)

private theorem local_exp {A : Set Site} (hB : IsLocalL2 μ A B) (hb : ∀ σ, |B σ| ≤ 1)
    (δ : ℝ) : IsLocalL2 μ A (fun σ => Real.exp (δ * B σ)) := by
  have hm : Measurable (fun σ => Real.exp (δ * B σ)) := (measurable_const.mul hB.measurable).exp
  refine ⟨hm, MemLp.of_bound hm.aestronglyMeasurable (Real.exp |δ|) ?_, ?_⟩
  · filter_upwards with σ
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact (le_abs_self _).trans ((abs_mul δ (B σ)).trans_le
      (mul_le_of_le_one_right (abs_nonneg _) (hb σ)))
  · intro σ τ h
    simp only [hB.dependsOn h]

private theorem exists_tilt_error (hr : IsReflectionPositiveState μ)
    (hB : IsLocalL2 μ (Metric.closedBall 0 r) B) (hb : ∀ σ, |B σ| ≤ 1)
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V) :
    ∃ K : ℝ, ∀ (δ : ℝ), |δ| ≤ 1 → ∀ F, IsLocalL2 μ (Metric.closedBall 0 r) F →
      (∀ σ, |F σ| ≤ 1) → ∀ R : ℕ, 1 ≤ R →
      let W := fun σ => Real.exp (δ * B σ)
      |windowCov μ R (W * F) V - windowCov μ R F V - δ * windowCov μ R (B * F) V| ≤
        K * δ^2 := by
  obtain ⟨C, hC, hc⟩ := exists_windowCov_bound
  let M := C * Real.sqrt ((1 + (r : ℝ)) * (1 + (s : ℝ)))
  refine ⟨M * Real.sqrt (variance V μ), ?_⟩
  intro δ hδ F hF hf R hR W
  let D := W * F - F - δ • (B * F)
  have hw := local_mul (local_exp hB hb δ) hF hf
  have hbf := local_mul hB hF hf
  have hD : IsLocalL2 μ (Metric.closedBall 0 r) D := (hw.sub hF).sub (hbf.smul δ)
  have hd (σ : SpinConfiguration N) : |D σ| ≤ δ^2 := by
    have hp : |δ * B σ| ≤ |δ| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb σ)
    have he : D σ = (Real.exp (δ * B σ) - 1 - δ * B σ) * F σ := by
      simp only [D, W, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
      ring
    rw [he, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (hf σ)).trans
      ((Real.abs_exp_sub_one_sub_id_le (hp.trans hδ)).trans ?_)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 2
  have hv : Real.sqrt (variance D μ) ≤ δ^2 := by
    have h := variance_le_sq_of_bounded (μ := μ) (X := D) (a := -(δ^2)) (b := δ^2)
      (ae_of_all _ fun σ => abs_le.mp (hd σ)) hD.measurable.aemeasurable
    rw [show (δ^2 - -(δ^2)) / 2 = δ^2 by ring] at h
    exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq (sq_nonneg δ))
  have hcov : |windowCov μ R D V| ≤ M * Real.sqrt (variance V μ) * δ^2 := by
    refine (hc hr hD hV R hR).trans ?_
    rw [mul_right_comm M]
    have hM : 0 ≤ M := mul_nonneg hC.le (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_left hv (mul_nonneg hM (Real.sqrt_nonneg _))
  unfold D at hcov
  rw [windowCov_sub_left hr (hw.sub hF).memLp (hbf.smul δ).memLp hV.memLp,
    windowCov_sub_left hr hw.memLp hF.memLp hV.memLp, windowCov_smul_left] at hcov
  exact hcov

private theorem tendsto_of_two_signs {a b d : ℕ → ℝ} {β K : ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : Tendsto b atTop (𝓝 0)) (hβ : 0 < β)
    (hp : ∀ R : ℕ, 1 ≤ R → ∀ δ : ℝ, |δ| ≤ 1 → |δ| < β/2 →
      -(δ * d R) ≤ |a R| + |δ| * |b R| + 2 * K * δ^2) :
    Tendsto d atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hs := h0.const_mul (2 * K)
  rw [mul_zero] at hs
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht1, htβ, hsmall⟩ := (hpos.and
    ((h0.eventually (gt_mem_nhds zero_lt_one)).and
      ((h0.eventually (gt_mem_nhds (half_pos hβ))).and (hs.eventually (gt_mem_nhds hε))))).exists
  have hlim : Tendsto (fun R => |a R| + t * |b R| + 2 * K * t^2)
      atTop (𝓝 (2 * K * t^2)) := by
    simpa only [abs_zero, mul_zero, add_zero, zero_add] using
      (ha.abs.add (hb.abs.const_mul t)).add_const (2 * K * t^2)
  have hlt : 2 * K * t^2 < t * ε := by
    rw [sq, ← mul_assoc, mul_comm t ε]
    exact mul_lt_mul_of_pos_right hsmall ht
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hlt)] with R hR hεR
  have h1 : |t| ≤ 1 := (abs_of_pos ht).trans_le (le_of_lt ht1)
  have h2 : |t| < β/2 := (abs_of_pos ht).trans_lt htβ
  have hl := hp R hR t h1 h2
  have hu := hp R hR (-t) (by rwa [abs_neg]) (by rwa [abs_neg])
  rw [abs_of_pos ht] at hl
  rw [abs_neg, abs_of_pos ht, neg_sq, neg_mul, neg_neg] at hu
  have hbound : |t * d R| ≤ |a R| + t * |b R| + 2 * K * t^2 :=
    abs_le.mpr ⟨by linarith only [hl], hu⟩
  rw [abs_mul, abs_of_pos ht] at hbound
  rw [Real.dist_eq, sub_zero]
  exact lt_of_mul_lt_mul_left (hbound.trans_lt hεR) ht.le

/-- Positivity after either sign of a sufficiently small bond tilt transfers
vanishing window covariance from the two readings to their product. -/
theorem zeroCross_mul_of_tilt {β : ℝ} (hr : IsReflectionPositiveState μ)
    (hHloc : IsLocalL2 μ (Metric.closedBall 0 r) H)
    (hBloc : IsLocalL2 μ (Metric.closedBall 0 r) B)
    (hV : IsLocalL2 μ (Metric.closedBall 0 s) V)
    (hHbound : ∀ σ, |H σ| ≤ 1) (hBbound : ∀ σ, |B σ| ≤ 1)
    (hH : ZeroCross μ H V) (hB : ZeroCross μ B V) (hβ : 0 < β)
    (hpos : ∀ δ : ℝ, |δ| < β/2 → ∀ R : ℕ,
      let W := fun σ => Real.exp (δ * B σ)
      0 ≤ (∫ σ, W σ ∂μ) * windowCov μ R (W * H) V -
        (∫ σ, W σ * H σ ∂μ) * windowCov μ R W V) :
    ZeroCross μ (B * H) V := by
  obtain ⟨K, hK⟩ := exists_tilt_error hr hBloc hBbound hV
  unfold ZeroCross at hH hB ⊢
  refine tendsto_of_two_signs (K := K) hH hB hβ ?_
  intro R hR δ hd hdβ
  let W := fun σ => Real.exp (δ * B σ)
  have hi : Integrable W μ := (local_exp hBloc hBbound δ).memLp.integrable (by norm_num)
  have hZ : 0 < ∫ σ, W σ ∂μ := integral_exp_pos hi
  have hmean : |∫ σ, W σ * H σ ∂μ| ≤ ∫ σ, W σ ∂μ := by
    refine abs_integral_le_integral_abs.trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hi ?_)
    filter_upwards with σ
    change |W σ * H σ| ≤ W σ
    have hw : 0 ≤ W σ := (Real.exp_pos _).le
    rw [abs_mul, abs_of_nonneg hw]
    exact mul_le_of_le_one_right hw (hHbound σ)
  have hp : 0 ≤ windowCov μ R (W * H) V + |windowCov μ R W V| := by
    have ht : -((∫ σ, W σ * H σ ∂μ) * windowCov μ R W V) ≤
        (∫ σ, W σ ∂μ) * |windowCov μ R W V| := by
      refine (neg_le_abs _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right hmean (abs_nonneg _)
    apply le_of_mul_le_mul_left _ hZ
    rw [mul_zero, mul_add]
    exact (hpos δ hdβ R).trans (by rw [sub_eq_add_neg]; exact add_le_add le_rfl ht)
  have ha : |windowCov μ R (W * H) V - windowCov μ R H V - δ * windowCov μ R (B * H) V| ≤
      K * δ^2 := hK δ hd H hHloc hHbound R hR
  have hzero : windowCov μ R (1 : SpinConfiguration N → ℝ) V = 0 :=
    windowCov_const_left μ R 1 V
  have hb : |windowCov μ R W V - δ * windowCov μ R B V| ≤ K * δ^2 := by
    simpa only [mul_one, hzero, sub_zero] using
      hK δ hd 1 (IsLocalL2.const μ _ 1) (fun _ => by simp) R hR
  have hc := (abs_sub_abs_le_abs_sub (windowCov μ R W V) (δ * windowCov μ R B V)).trans hb
  rw [abs_mul] at hc
  linarith only [hp, (abs_le.mp ha).2, hc, le_abs_self (windowCov μ R H V)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial
