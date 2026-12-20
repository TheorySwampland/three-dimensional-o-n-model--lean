module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Tilt
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Tangent

/-! The endpoint tangent inequality in the unnormalized variables of
the two strict integrals. The measure may carry arbitrary total mass. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi

open MeasureTheory Filter
open scoped ComplexConjugate

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {W : Ω → ℝ} {P Q : Ω → ℂ} {turn : Circle → Ω → Ω}

theorem Rotating.eval_one (h : Rotating μ turn W P Q) : tilt μ W P Q 1 =
    ∫ ω, (Complex.exp (P ω + conj (Q ω))).re * W ω ∂μ := by
  have hi : Integrable (fun ω => (W ω : ℂ) * Complex.exp (P ω + conj (Q ω))) μ :=
    ((Complex.continuous_ofReal.comp h.weight).mul
      (h.first.add h.second.star).cexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [tilt,Complex.ofReal_one,one_mul,real_integral_eq hi,Complex.re_ofReal_mul,
    mul_comm (W _)]

theorem Rotating.exp_gap (h : Rotating μ turn W P Q) (d : ℝ) :
    (∫ ω, expGap P Q d ω * W ω ∂μ) =
      tilt μ W P Q 1 - Real.exp d * ∫ ω, W ω ∂μ := by
  have hi : Integrable (fun ω => (Complex.exp (P ω + conj (Q ω))).re * W ω) μ :=
    ((Complex.continuous_re.comp (h.first.add h.second.star).cexp).mul h.weight).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hw := h.weight.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  simp only [expGap,sub_mul]
  rw [integral_sub hi (hw.const_mul _),integral_const_mul,h.eval_one]

theorem Rotating.pair_gap (h : Rotating μ turn W P Q) (d : ℝ) :
    (∫ ω, pairGap P Q d ω * W ω ∂μ) =
      d * (∫ ω, W ω ∂μ) - ∫ ω, (P ω * conj (Q ω)).re * W ω ∂μ := by
  have hi : Integrable (fun ω => (P ω * conj (Q ω)).re * W ω) μ :=
    ((Complex.continuous_re.comp (h.first.mul h.second.star)).mul h.weight).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hw := h.weight.integrable_of_hasCompactSupport (μ := μ) (.of_compactSpace _)
  simp only [pairGap,sub_mul]
  rw [integral_sub (hw.const_mul _) hi,integral_const_mul]

theorem Rotating.estimate (h : Rotating μ turn W P Q) (hr : RayBound (tilt μ W P Q))
    (hp : 0 < ∫ ω, W ω ∂μ) :
    tilt μ W P Q 1 / (∫ ω, W ω ∂μ) ≤ Real.exp
      ((∫ ω, (P ω * conj (Q ω)).re * W ω ∂μ) / (∫ ω, W ω ∂μ)) := by
  rw [← h.origin] at hp ⊢
  exact hr.tangent hp h.derivative

theorem Rotating.no_gap (h : Rotating μ turn W P Q) (hr : RayBound (tilt μ W P Q))
    (hp : 0 < ∫ ω, W ω ∂μ) (d : ℝ)
    (h₁ : 0 < ∫ ω, expGap P Q d ω * W ω ∂μ)
    (h₂ : 0 < ∫ ω, pairGap P Q d ω * W ω ∂μ) : False := by
  rw [h.exp_gap,sub_pos,← lt_div_iff₀ hp] at h₁
  rw [h.pair_gap,sub_pos,← div_lt_iff₀ hp] at h₂
  exact (h₁.trans_le (h.estimate hr hp)).asymm (Real.exp_strictMono h₂)

theorem productLaw_ne_zero {V : Type} [Fintype V] (w : V → Profile) : productLaw w ≠ 0 := by
  apply Measure.measure_univ_ne_zero.mp
  rw [productLaw,Measure.pi_univ]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => Measure.measure_univ_ne_zero.mpr (NeZero.ne _)

theorem integral_weight_pos {V : Type} [Fintype V] (w : V → Profile) {W : (V → Rotor) → ℝ}
    (hc : Continuous W) (hw : ∀ ω, 0 < W ω) : 0 < ∫ ω, W ω ∂productLaw w := by
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hw ω).le)
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _)),
    Function.support_eq_univ (fun ω => (hw ω).ne'),Measure.measure_univ_pos]
  exact productLaw_ne_zero w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Multi
end
