module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Square
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Move
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Fourth
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Reading

/-! Recover the spin from products in a fixed window. The radius
of this inner window tends to infinity only after taking the large-box
limit of each fixed product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology InnerProductSpace
open QFTModel.ONModel3D.StatisticalMechanics
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

namespace Longitudinal

open ProbabilityTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 IsReflectionPositiveState)

variable {N : ℕ+} {μ : Measure (SpinConfiguration N)} [IsProbabilityMeasure μ]
  {X : SpinConfiguration N → ℝ} {m : ℝ}

def windowMean (b : ℕ) (X : SpinConfiguration N → ℝ) : SpinConfiguration N → ℝ :=
  ((box b).card : ℝ)⁻¹ • windowSum b X

theorem windowCov_mean_sq (hr : IsReflectionPositiveState μ) (hX : Continuous X)
    (b R : ℕ) (m : ℝ) :
    windowCov μ R (fun σ => (windowMean b X σ - m)^2) X =
      windowCov μ R (windowMean b X ^ 2) X - 2*m * windowCov μ R (windowMean b X) X := by
  have hc : Continuous (windowMean b X) := (continuous_windowSum hX b).const_smul _
  have ha : MemLp (windowMean b X ^ 2) 2 μ :=
    (hc.pow 2).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hb : MemLp ((2*m) • windowMean b X) 2 μ :=
    (hc.const_smul _).memLp_of_hasCompactSupport (.of_compactSpace _)
  have hx := hX.memLp_of_hasCompactSupport (μ := μ) (p := 2) (.of_compactSpace _)
  have he : (fun σ => (windowMean b X σ - m)^2) =
      (windowMean b X ^ 2 - (2*m) • windowMean b X) + fun _ => m^2 := by
    funext σ
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,Pi.smul_apply,smul_eq_mul]
    ring
  rw [he,windowCov_add_left hr (ha.sub hb) (memLp_const _) hx,windowCov_const_left,add_zero,
    windowCov_sub_left hr ha hb hx,windowCov_smul_left]

theorem exists_centered_sq_bound (hr : IsReflectionPositiveState μ)
    (hX : Continuous X) (hx : IsLocalL2 μ (Metric.closedBall 0 (0 : ℕ)) X)
    {K : ℝ} (hK : 0 < K) (hfour : ∀ b : ℕ, 1 ≤ b →
      (∫ σ, (windowMean b X σ - m)^4 ∂μ) ≤ K / (b : ℝ)^2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℕ, 1 ≤ b → ∀ R : ℕ, 1 ≤ R →
      |windowCov μ R (fun σ => (windowMean b X σ - m)^2) X| ≤ Real.sqrt (C / b) := by
  obtain ⟨D,hD,H⟩ := exists_windowCov_self_bound
  have hvar := variance_nonneg X μ
  refine ⟨D * (2*K) * (D * variance X μ),by positivity,fun b hb R hR => ?_⟩
  let W := fun σ => (windowMean b X σ - m)^2
  have hw : IsLocalL2 μ (Metric.closedBall 0 b) W :=
    isLocalL2_windowMean_sub_sq hX hx b m
  have hb' : 1 ≤ (b : ℝ) := by exact_mod_cast hb
  have hp := zero_lt_one.trans_le hb'
  have hv : variance W μ ≤ K / (b : ℝ)^2 := by
    refine (variance_le_expectation_sq hw.memLp.aestronglyMeasurable).trans ?_
    simpa only [W,Pi.pow_apply,← pow_mul] using hfour b hb
  have h₁ : windowCov μ R W W ≤ D * (2*K) / b := by
    refine (H hr hw R hR).trans ?_
    rw [mul_assoc, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hv (by positivity :
      0 ≤ 1 + (b:ℝ))).trans ?_) hD.le
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hp]
    nlinarith only [mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ K * b)]
  have h₂ : windowCov μ R X X ≤ D * variance X μ := by
    simpa using H hr hx R hR
  have h₀ : 0 ≤ windowCov μ R X X := by
    rw [windowCov_self hr hx]
    exact div_nonneg (variance_nonneg _ _) (by positivity)
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  refine (windowCov_sq_le hr hw hx R).trans ((mul_le_mul h₁ h₂ h₀ (by positivity)).trans_eq ?_)
  ring

theorem zeroCross_of_window_products (hr : IsReflectionPositiveState μ)
    (hX : Continuous X) (hx : IsLocalL2 μ (Metric.closedBall 0 (0 : ℕ)) X)
    (hbound : ∀ σ, |X σ| ≤ 1) (hm : 0 < m)
    (hfour : ∃ K : ℝ, 0 < K ∧ ∀ b : ℕ, 1 ≤ b →
      (∫ σ, (windowMean b X σ - m)^4 ∂μ) ≤ K / (b : ℝ)^2)
    (hz : ∀ u v : Site, ZeroCross μ ((X ∘ shift u) * (X ∘ shift v)) X) :
    ZeroCross μ X X := by
  obtain ⟨K,hK,H⟩ := hfour
  obtain ⟨C,_,hC⟩ := exists_centered_sq_bound hr hX hx hK H
  have hc := (tendsto_const_div_atTop_nhds_zero_nat C).sqrt
  rw [Real.sqrt_zero] at hc
  have ht : Tendsto (fun R : ℕ => 2*m * windowCov μ R X X) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨b,hb,hs⟩ := ((eventually_ge_atTop 1).and
      (hc.eventually (gt_mem_nhds (half_pos hε)))).exists
    have ha := tendsto_windowCov_average_sub hr hx hx hbound b
    have hp := zeroCross_windowMean_sq hr hX hx.memLp hz b
    have hh := (show Tendsto (fun R => windowCov μ R (windowMean b X ^ 2) X)
      atTop (𝓝 0) from hp).sub (ha.const_mul (2*m))
    simp only [mul_zero, sub_zero] at hh
    filter_upwards [eventually_ge_atTop 1,Metric.tendsto_nhds.mp hh (ε/2) (half_pos hε)]
      with R hR hs'
    have he := (hC b hb R hR).trans_lt hs
    rw [windowCov_mean_sq hr hX] at he
    change dist (windowCov μ R (windowMean b X ^ 2) X - 2*m *
      (windowCov μ R (windowMean b X) X - windowCov μ R X X)) 0 < _ at hs'
    rw [Real.dist_eq,sub_zero,abs_lt] at hs' ⊢
    rw [abs_lt] at he
    constructor <;> linarith
  unfold ZeroCross
  simpa only [mul_div_cancel_left₀ _ (show (2:ℝ)*m ≠ 0 by positivity),zero_div] using
    ht.div_const (2*m)

end Longitudinal

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
