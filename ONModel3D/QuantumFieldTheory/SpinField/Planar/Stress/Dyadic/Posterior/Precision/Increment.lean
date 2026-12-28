module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision.Zero
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Precision

/-! Innovation isometry on the actual pair of Gaussian tables. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior

open MeasureTheory Filter ProbabilityTheory
open StatisticalMechanics.FixedCenter.Five
open scoped Topology

namespace Precision

variable {Ω I J : Type} [MeasurableSpace Ω] [TopologicalSpace Ω] [CompactSpace Ω]
    [OpensMeasurableSpace Ω] [Fintype I] [Fintype J]
    {A : I → Ω → ℝ} {B : J → Ω → ℝ} {h k : ℝ}

variable {X : Ω → ℝ}

omit [CompactSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω] in
theorem zero_mean {K : Type} [Fintype K] (μ : ProbabilityMeasure Ω)
    {T U : K → Ω → ℝ} (h : ∀ i, T i = U i ∨ T i = 0) (X : Ω → ℝ) (p : Sample Ω K) :
    mean μ T X p = ∫ x, X x ∂post μ T (report U p) := by
  change (∫ x, X x ∂post μ T (report T p)) = _
  refine congrArg (fun P => ∫ x, X x ∂P) (post_eq_zero μ T (report T p) (report U p) ?_)
  intro i
  rcases h i with he | he
  · exact Or.inl (by rw [report_apply, report_apply, he])
  exact Or.inr he

theorem integral_cross_right (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (hX : Continuous X) (h : ℝ) :
    (∫ k in (0 : ℝ)..1, ∑ j, cross μ (two A B h k) X (B j)) =
      risk μ (two A B h 0) X - risk μ (two A B h 1) X := by
  let S (t : ℝ) := two A B h t
  have hs (t : ℝ) := continuous_two hA hB h t
  have ht (u : I ⊕ J) (x : Ω) : Continuous fun t => S t u x :=
    continuous_two_at A B continuous_const continuous_id u x
  have hr := continuous_risk μ (S := S) hs ht hX
  have hc : Continuous (fun t => ∑ j, cross μ (S t) X (B j)) :=
    continuous_finsetSum _ fun j _ => continuous_cross μ (S := S) hs ht hX (hB j)
  have hd (k : ℝ) (hk : 0 < k) : HasDerivAt (fun t => risk μ (S t) X)
      (-(∑ j, cross μ (S k) X (B j))) k := by
    have hu := (risk_right_derivative μ hA hB hX h (Real.sqrt k)).comp k
      (Real.hasDerivAt_sqrt hk.ne')
    have hp := Real.sqrt_pos.mpr hk
    change HasDerivAt (fun t => risk μ (S t) X)
      (-(2 * (Real.sqrt k * ∑ j, cross μ (S k) X (B j))) *
        (1 / (2 * Real.sqrt k))) k at hu
    convert hu using 1
    field_simp
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    hr.continuousOn (fun k hk => hd k hk.1) (hc.neg.intervalIntegrable 0 1)
  change (∫ k in (0 : ℝ)..1, -(∑ j, cross μ (S k) X (B j))) =
    risk μ (S 1) X - risk μ (S 0) X at he
  rw [intervalIntegral.integral_neg, neg_eq_iff_eq_neg, neg_sub] at he
  exact he

theorem gain_difference {K : Type} [Fintype K] (μ : ProbabilityMeasure Ω)
    {S : ℝ → K → Ω → ℝ} (hS : ∀ k i, Continuous (S k i))
    (hz : ∀ i, S 0 i = S 1 i ∨ S 0 i = 0) (hX : Continuous X) :
    value μ (S 1) X - value μ (S 0) X =
      ∫ p, (mean μ (S 1) X p - mean μ (S 0) X p) ^ 2
        ∂μ.toMeasure.prod (Heat.noise K) := by
  let m (k : ℝ) (y : K → ℝ) := ∫ x, X x ∂post μ (S k) y
  let F (z : Sample Ω K) :=
    (2 * X z.1 * m 1 z.2 - m 1 z.2 ^ 2) - (2 * X z.1 * m 0 z.2 - m 0 z.2 ^ 2)
  have hs (k : ℝ) (u) := (hS k u).measurable
  have hm (k : ℝ) : Measurable (m k) :=
    measurable_post_mean μ (hs k) measurable_id (F := fun _ => X) (hX.measurable.comp measurable_snd)
  have ha (k : ℝ) : Measurable fun z : Sample Ω K =>
      2 * X z.1 * m k z.2 - m k z.2 ^ 2 :=
    ((measurable_const.mul (hX.measurable.comp measurable_fst)).mul
      ((hm k).comp measurable_snd)).sub (((hm k).comp measurable_snd).pow_const 2)
  have hf : Measurable F := (ha 1).sub (ha 0)
  have h₀ (p) : mean μ (S 0) X p = m 0 (report (S 1) p) :=
    zero_mean μ hz X p
  have he (p) : gain μ (S 1) X p - gain μ (S 0) X p = F (p.1, report (S 1) p) := by
    rw [gain, gain, h₀]
    rfl
  have hi (k : ℝ) := integrable_gain μ (hS k) hX
  have hu : Integrable (fun p => F (p.1, report (S 1) p))
      (μ.toMeasure.prod (Heat.noise K)) :=
    ((hi 1).sub (hi 0)).congr (.of_forall he)
  refine (integral_sub (hi 1) (hi 0)).symm.trans
    ((integral_congr_ae (.of_forall he)).trans ((exchange (hs 1) hf hu).trans ?_))
  refine integral_congr_ae (.of_forall fun p => ?_)
  let y := report (S 1) p
  let P := post μ (S 1) y
  have hp : IsProbabilityMeasure P := post_probability μ (hs 1) y
  have hx : Integrable X P := hX.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (k : ℝ) : Integrable (fun x => 2 * X x * m k y - m k y ^ 2) P :=
    ((hx.const_mul 2).mul_const _).sub (integrable_const _)
  change (∫ x, (2 * X x * m 1 y - m 1 y ^ 2) - (2 * X x * m 0 y - m 0 y ^ 2) ∂P) =
    (m 1 y - mean μ (S 0) X p) ^ 2
  rw [h₀, integral_sub (hj 1) (hj 0),
    integral_sub ((hx.const_mul 2).mul_const _) (integrable_const _),
    integral_sub ((hx.const_mul 2).mul_const _) (integrable_const _)]
  simp only [integral_mul_const, integral_const_mul, integral_const, probReal_univ, one_smul]
  change (2 * m 1 y * m 1 y - m 1 y ^ 2) - (2 * m 1 y * m 0 y - m 0 y ^ 2) =
    (m 1 y - m 0 y) ^ 2
  ring

/-- Both estimates are evaluated on the same hidden state and the
same noise. The second block in the baseline has zero amplitude. -/
theorem integral_increment (μ : ProbabilityMeasure Ω)
    (hA : ∀ i, Continuous (A i)) (hB : ∀ j, Continuous (B j))
    (hX : Continuous X) (h : ℝ) :
    (∫ p, (mean μ (two A B h 1) X p - mean μ (two A B h 0) X p) ^ 2
      ∂μ.toMeasure.prod (Heat.noise (I ⊕ J))) =
      ∫ k in (0 : ℝ)..1, ∑ j, cross μ (two A B h k) X (B j) := by
  have hz (i : I ⊕ J) : two A B h 0 i = two A B h 1 i ∨ two A B h 0 i = 0 := by
    cases i with
    | inl i => exact Or.inl rfl
    | inr j => exact Or.inr (by ext x; simp [two, scale])
  rw [integral_cross_right μ hA hB hX h,
    ← gain_difference μ (S := two A B h) (continuous_two hA hB h) hz hX,
    risk_eq μ (continuous_two hA hB h 0) hX, risk_eq μ (continuous_two hA hB h 1) hX]
  ring

end Precision

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Posterior
end
