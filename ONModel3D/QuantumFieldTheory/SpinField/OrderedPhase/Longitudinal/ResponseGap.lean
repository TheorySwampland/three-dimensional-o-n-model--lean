module

public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.ProjectedResponse
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.SignalClip
public import Mathlib.Order.Filter.Curry

/-! Removing the truncation in longitudinal-zero/sparse.md, lines 62–72.
For a fixed coarse projection the clipping cost depends only on second
moments. The finer cost is taken to zero with the strength fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Longitudinal.Sparse

def responseGap (s M d R : ℝ) : ℝ :=
  Real.sqrt (M^2 * Real.exp (s * M^2) *
    (Real.sqrt (Real.exp (1/2)) * Real.sqrt (2 * (Real.exp ((2*s)^2 * d) - 1)) +
      2 * s^2 / R * (Real.sqrt (Real.exp (1/2)) *
        Real.sqrt (2 * (Real.exp ((2*s)^2 * d) - 1)) + 4 * Real.sqrt (Real.exp (1/2)))))

theorem tendsto_responseGap {ι : Type*} {l : Filter ι} {d R : ι → ℝ}
    (s M : ℝ) (hd : Tendsto d l (𝓝 0)) (hR : Tendsto R l atTop) :
    Tendsto (fun i => responseGap s M (d i) (R i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => 2 * (Real.exp ((2*s)^2 * d i) - 1)) l (𝓝 0) := by
    simpa using (((hd.const_mul ((2*s)^2)).rexp.sub_const 1).const_mul 2)
  simpa only [responseGap,Real.sqrt_zero] using
    (tendsto_overlap_bound (Real.exp (1/2)) (M^2 * Real.exp (s * M^2)) ht
      (hR.const_div_atTop (2*s^2))).sqrt

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {B r F G : Ω → ℝ} {M : ℝ}

theorem response_le_of_clip (hM : 0 < M) (hB : Measurable B) (hr : Measurable r)
    (hB₂ : Integrable (fun x => B x ^ 2) μ) (hr₂ : Integrable (fun x => r x ^ 2) μ)
    (hF : Measurable F) (hG : Measurable G) (hf : ∀ x, |F x| ≤ 1) (hg : ∀ x, |G x| ≤ 1) :
    |∫ x, B x * F x ∂μ| ≤ |∫ x, B x * G x ∂μ| +
      2 * ((2 * (∫ x, B x^2 ∂μ) + ∫ x, r x^2 ∂μ) / M) +
      |∫ x, truncate M (B x) (r x) * (F x - G x) ∂μ| := by
  have hf' := abs_integral_sub_truncate_mul_le μ hM hB hr hB₂ hr₂ hF hf
  have hg' := abs_integral_sub_truncate_mul_le μ hM hB hr hB₂ hr₂ hG hg
  simp_rw [mul_sub]
  rw [integral_sub (integrable_truncate_mul μ hM hB hr hF hf)
    (integrable_truncate_mul μ hM hB hr hG hg)]
  generalize (∫ x, B x * F x ∂μ) = a at *
  generalize (∫ x, B x * G x ∂μ) = b at *
  generalize (∫ x, truncate M (B x) (r x) * F x ∂μ) = c at *
  generalize (∫ x, truncate M (B x) (r x) * G x ∂μ) = d at *
  linarith [abs_sub_abs_le_abs_sub a c, abs_sub_abs_le_abs_sub c d, abs_sub_abs_le_abs_sub d b,
    abs_sub_comm d b]

variable {I : Type*} [Fintype I] [DecidableEq I]
  [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω] [OpensMeasurableSpace Ω]
  {u : Ω → EuclideanSpace ℝ I} {K P₀ P : EuclideanSpace ℝ I →ₗ[ℝ] EuclideanSpace ℝ I}
  {a R t : ℝ} {h : (I → Record) → ℝ}

theorem abs_response_gap_le (hu : Continuous u) (hk : K.IsSymmetric)
    (hp : ∀ v, 0 ≤ ⟪v,K v⟫_ℝ)
    (hm : ∀ v, (∫ x, Real.exp ⟪v,u x⟫_ℝ ∂μ) ≤ Real.exp (⟪v,K v⟫_ℝ / 2))
    (h₀ : IsProjection P₀) (hP : IsProjection P) (hn : ∀ x, P (P₀ x) = P₀ x)
    (ha : a ∈ Set.Ioo 0 1) (hR : 0 < R) (hc : (Fintype.card I : ℝ) ≤ R^3)
    (hlarge : 2 * intensity t a ≤ R^2)
    (hsig : ∀ x i, a + R * u x i ∈ Set.Icc 0 1)
    (hproj : ∀ x i, a + R * P (u x) i ∈ Set.Icc 0 1)
    (hM : 0 < M) (hB : Measurable B) (hB₂ : Integrable (fun x => B x ^ 2) μ)
    (hh : ∀ ω, |h ω| ≤ 1) (hs : (2 * intensity t a)^2 * cost K P₀ ≤ 1/2) :
    |∫ x, B x * response (t^2 / R^2) a R h (u x) ∂μ| ≤
      |∫ x, B x * response (t^2 / R^2) a R h (P (u x)) ∂μ| +
      2 * ((2 * (∫ x, B x^2 ∂μ) + ∫ x, ‖P₀ (u x)‖^2 ∂μ) / M) +
        responseGap (intensity t a) M (cost K P) R := by
  have hb (v : ℝ) (hv : a + R * v ∈ Set.Icc 0 1) : |v| ≤ R⁻¹ := by
    rw [← one_div,le_div_iff₀ hR,← abs_of_pos hR,← abs_mul,abs_le]
    rw [mul_comm v R]
    constructor <;> linarith [hv.1,hv.2,ha.1,ha.2]
  have hr : Continuous (fun x => ‖P₀ (u x)‖) := (P₀.continuous_of_finiteDimensional.comp hu).norm
  have hrate := rate_mem_of_intensity ha hR hlarge
  refine (response_le_of_clip μ hM hB hr.measurable hB₂
    ((hr.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((continuous_response _ _ _ h).comp hu).measurable
    ((continuous_response _ _ _ h).comp (P.continuous_of_finiteDimensional.comp hu)).measurable
    (fun x => abs_response_le hrate hh (hsig x))
    (fun x => abs_response_le hrate hh (hproj x))).trans (add_le_add le_rfl ?_)
  exact Real.le_sqrt_of_sq_le (integral_projected_response_sq_le μ hu hk hp hm h₀ hP hn ha hR
    hc hlarge (fun x i => hb _ (hsig x i)) (fun x i => hb _ (hproj x i)) hM
    (integrable_truncate μ hM hB hr.measurable) (fun _ => abs_truncate_le hM _ _)
    (fun _ => le_of_truncate_ne_zero) hh hs)

end Longitudinal.Sparse

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase
end
