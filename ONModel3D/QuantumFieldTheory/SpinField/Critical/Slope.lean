module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Ward
public import Mathlib.Probability.Moments.Tilted
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! A one-variable pressure argument. If t times the tilted variance
does not exceed the tilted mean on the positive axis, then the slope
of the mean divided by t is bounded by the zero-field variance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory

/-- The function m(t)/t is nonincreasing on t>0. Its right limit at
zero is m'(0), so the differential inequality also bounds m'(t). -/
theorem deriv_le_zero_field {m : ℝ → ℝ} (hm : Differentiable ℝ m) (h0 : m 0 = 0)
    (h : ∀ t : ℝ, 0 < t → deriv m t * t ≤ m t) {u : ℝ} (hu : 0 < u) :
    deriv m u ≤ deriv m 0 := by
  let q (t : ℝ) := m t / t
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt q ((deriv m t * t - m t) / t^2) t := by
    simpa only [id_eq, mul_one] using
      (hm t).hasDerivAt.fun_div (hasDerivAt_id' t) ht.ne'
  have hanti : AntitoneOn q (Ioi 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt) ?_
    intro t ht
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (h t (interior_subset ht))) (sq_nonneg _)
  have hl : Tendsto q (𝓝[>] 0) (𝓝 (deriv m 0)) := by
    simpa only [q, zero_add, h0, sub_zero, smul_eq_mul, inv_mul_eq_div] using
      (hm 0).hasDerivAt.tendsto_slope_zero_right
  refine ((le_div_iff₀ hu).mpr (h u hu)).trans (ge_of_tendsto hl ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu)] with t ht htu
  exact hanti ht hu (le_of_lt htu)

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [OpensMeasurableSpace Ω]

theorem mem_interior_integrableExpSet (ρ : ProbabilityMeasure Ω) {X : Ω → ℝ}
    (hc : Continuous X) (t : ℝ) : t ∈ interior (integrableExpSet X ρ.toMeasure) := by
  have h : integrableExpSet X ρ.toMeasure = univ := by
    apply Set.eq_univ_of_forall
    intro s
    exact (show Continuous fun ω => Real.exp (s * X ω) from
      (continuous_const.mul hc).rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [h, interior_univ]
  exact mem_univ _

/-- Integrate the longitudinal differential inequality through the
cumulant-generating function. The normalization of ρ gives F(0)=0. -/
theorem integral_exp_le_of_slope (ρ : ProbabilityMeasure Ω) {X : Ω → ℝ}
    (hc : Continuous X) (h0 : (∫ ω, X ω ∂ρ.toMeasure) = 0)
    (h : ∀ t : ℝ, 0 < t →
      Var[X; ρ.toMeasure.tilted (fun ω => t * X ω)] * t ≤
        ∫ ω, X ω ∂(ρ.toMeasure.tilted (fun ω => t * X ω))) :
    (∫ ω, Real.exp (X ω) ∂ρ.toMeasure) ≤ Real.exp ((∫ ω, (X ω)^2 ∂ρ.toMeasure) / 2) := by
  have hint := mem_interior_integrableExpSet ρ hc
  let m := deriv (cgf X ρ.toMeasure)
  have hm : Differentiable ℝ m :=
    fun t => (analyticAt_cgf (hint t)).deriv.differentiableAt
  have hm0 : m 0 = 0 := by unfold m; rw [deriv_cgf_zero (hint 0), h0, zero_div]
  have hdm (t : ℝ) : iteratedDeriv 2 (cgf X ρ.toMeasure) t = deriv m t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have h0' : deriv m 0 = ∫ ω, (X ω)^2 ∂ρ.toMeasure := by
    rw [← hdm, iteratedDeriv_two_cgf (hint 0)]
    simp [show deriv (cgf X ρ.toMeasure) 0 = 0 from hm0]
  have hle (t : ℝ) (ht : 0 < t) : deriv m t * t ≤ m t := by
    have hs := h t ht
    rw [variance_tilted_mul (hint t), integral_tilted_mul_self (hint t), hdm] at hs
    exact hs
  obtain ⟨u,hu,he⟩ := exists_cgf_eq_iteratedDeriv_two_cgf_mul zero_lt_one h0 (fun t _ => hint t)
  have hl := deriv_le_zero_field hm hm0 hle hu.1
  have hmgf : (∫ ω, Real.exp (X ω) ∂ρ.toMeasure) = Real.exp (cgf X ρ.toMeasure 1) := by
    rw [exp_cgf (interior_subset (s := integrableExpSet X ρ.toMeasure) (hint 1))]
    simp [mgf]
  rw [hmgf, Real.exp_le_exp, he, hdm, one_pow, mul_one, ← h0']
  exact div_le_div_of_nonneg_right hl (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
