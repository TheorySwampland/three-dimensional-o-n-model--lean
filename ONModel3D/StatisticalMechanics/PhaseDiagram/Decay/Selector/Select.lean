module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Weight.Chain
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The concentration of the mean weight and the vanishing of the remainder, steps two to four
of the assembly in decay-vanish.md, section five. `q` and `q'` are the mean weights at the two
points of one circle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector

open MeasureTheory Set Polynomial

/-- A polynomial close to a cap of height one and width `η` on an interval. -/
theorem exists_cap {c M η ε : ℝ} (hη : 0 < η) (hε : 0 < ε) (hc : c ∈ Icc 0 M) :
    ∃ h : ℝ[X], 1 - ε ≤ h.eval c ∧ ∀ t ∈ Icc 0 M, |h.eval t| ≤ 1 + ε ∧
      (η ≤ |t - c| → |h.eval t| ≤ ε) := by
  let f (t : ℝ) : ℝ := max 0 (1 - |t - c| / η)
  have hf : Continuous f := by fun_prop
  obtain ⟨h, hh⟩ := exists_polynomial_near_of_continuousOn 0 M f hf.continuousOn ε hε
  have h01 (t : ℝ) : 0 ≤ f t ∧ f t ≤ 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (by linarith [show 0 ≤ |t - c| / η by positivity])⟩
  refine ⟨h, ?_, fun t ht => ⟨?_, fun hd => ?_⟩⟩
  · have h1 := (abs_lt.mp (hh c hc)).1
    have h2 : f c = 1 := by simp [f]
    linarith
  · have h1 := abs_lt.mp (hh t ht)
    have h2 := h01 t
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have h2 : f t = 0 := max_eq_left (by rw [sub_nonpos, one_le_div hη]; exact hd)
    have h1 := hh t ht
    rw [h2, sub_zero] at h1
    exact h1.le

variable {Ω : Type*} [MeasurableSpace Ω] {m : Measure Ω} [IsFiniteMeasure m] {q q' : Ω → ℝ}

/-- The final estimate. The mass is `C` up to small errors: `lower` is the reflected square of
the magnetic projection, `upper` the number of circles which meet a tube. -/
theorem mass_le {C B c η e M ε : ℝ} {h : ℝ[X]} (hq : Measurable q) (hq' : Measurable q')
    (hr : ∀ ω, q ω ∈ Ioc 0 M) (hr' : ∀ ω, q' ω ∈ Icc 0 M) (hη : η < c)
    (hε : 0 ≤ ε) (hh : ∀ t ∈ Icc 0 M, |h.eval t| ≤ 1 + ε ∧ (η ≤ |t - c| → |h.eval t| ≤ ε))
    (upper : ∫ ω, q ω ∂m ≤ C + e) (lower : C - e ≤ ∫ ω, h.eval (q ω) * h.eval (q' ω) ∂m)
    (hinv : Integrable (fun ω => (q ω)⁻¹) m) (inverse : ∫ ω, (q ω)⁻¹ ∂m ≤ B)
    (hB : m.real univ ≤ B) :
    m.real univ ≤ (C + e) / (c - η) +
      √(B * (C + e - (c - η) * ((C - e - 2 * ε * (1 + ε) * B) / (1 + ε) ^ 2))) := by
  have hcη : 0 < c - η := sub_pos.mpr hη
  let A : Set Ω := {ω | |q ω - c| < η}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hqi : Integrable q m := Integrable.of_bound hq.aestronglyMeasurable M (.of_forall fun ω => by
    rw [Real.norm_of_nonneg (hr ω).1.le]; exact (hr ω).2)
  have hB0 : 0 ≤ B := measureReal_nonneg.trans hB
  -- the mass near `c`
  have h1 : C - e ≤ (1 + ε) ^ 2 * m.real A + 2 * ε * (1 + ε) * B := by
    have h2 (ω : Ω) : h.eval (q ω) * h.eval (q' ω) ≤
        A.indicator (fun _ => (1 + ε) ^ 2) ω + ε * (1 + ε) := by
      have h3 := hh (q ω) ⟨(hr ω).1.le, (hr ω).2⟩
      have h4 := hh (q' ω) (hr' ω)
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, sq]
        have := mul_le_mul h3.1 h4.1 (abs_nonneg _) (by positivity)
        have : 0 ≤ ε * (1 + ε) := by positivity
        linarith
      · rw [indicator_of_notMem hω, zero_add]
        exact mul_le_mul (h3.2 (not_lt.mp hω)) h4.1 (abs_nonneg _) hε
    have h5 : Integrable (A.indicator fun _ => (1 + ε) ^ 2) m := (integrable_const _).indicator hA
    have h6 : Integrable (fun ω => h.eval (q ω) * h.eval (q' ω)) m := by
      refine Integrable.of_bound ((h.continuous.measurable.comp hq).mul
        (h.continuous.measurable.comp hq')).aestronglyMeasurable ((1 + ε) * (1 + ε))
        (.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]
      rw [abs_mul]
      exact mul_le_mul (hh _ ⟨(hr ω).1.le, (hr ω).2⟩).1 (hh _ (hr' ω)).1 (abs_nonneg _) (by positivity)
    refine lower.trans ((integral_mono h6 (h5.add (integrable_const _)) h2).trans ?_)
    rw [integral_add' h5 (integrable_const _), integral_indicator hA, setIntegral_const, integral_const,
      smul_eq_mul, smul_eq_mul]
    have : m.real univ * (ε * (1 + ε)) ≤ B * (ε * (1 + ε)) := by gcongr
    have h7 : 0 ≤ B * (ε * (1 + ε)) := by positivity
    nlinarith
  have h2 : (C - e - 2 * ε * (1 + ε) * B) / (1 + ε) ^ 2 ≤ m.real A := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h3 : (c - η) * m.real A ≤ ∫ ω in A, q ω ∂m := by
    have h4 := setIntegral_mono_on (μ := m) (s := A) (f := fun _ => c - η) (g := q)
      (integrable_const _).integrableOn hqi.integrableOn hA fun ω hω => by
        have := (abs_lt.mp (show |q ω - c| < η from hω)).1
        linarith
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at h4
  have h4 := integral_add_compl hA hqi
  have h5 : 0 ≤ ∫ ω in Aᶜ, q ω ∂m := setIntegral_nonneg hA.compl fun ω _ => (hr ω).1.le
  -- the rest
  have h6 : m.real Aᶜ ^ 2 ≤ B * ∫ ω in Aᶜ, q ω ∂m := by
    have h9 : ∫ ω in Aᶜ, (q ω)⁻¹ ∂m ≤ B := (setIntegral_le_integral hinv
      (.of_forall fun ω => inv_nonneg.mpr (hr ω).1.le)).trans inverse
    have h10 (s : ℝ) : 0 ≤ (∫ ω in Aᶜ, q ω ∂m) * (s * s) + -2 * m.real Aᶜ * s +
        ∫ ω in Aᶜ, (q ω)⁻¹ ∂m := by
      have h11 : 0 ≤ ∫ ω in Aᶜ, (q ω * (s * s) + -2 * s + (q ω)⁻¹) ∂m :=
        setIntegral_nonneg hA.compl fun ω _ => by
          have h12 := (hr ω).1
          have h13 : q ω * (s * s) + -2 * s + (q ω)⁻¹ = (q ω)⁻¹ * (q ω * s - 1) ^ 2 := by
            field_simp
            ring
          rw [h13]
          positivity
      have hi1 := (hqi.mul_const (s * s)).integrableOn (s := Aᶜ)
      have hi2 : IntegrableOn (fun _ => -2 * s) Aᶜ m := (integrable_const _).integrableOn
      have hi3 : IntegrableOn (fun ω => q ω * (s * s) + -2 * s) Aᶜ m := hi1.add hi2
      rw [integral_add hi3 hinv.integrableOn, integral_add hi1 hi2, integral_mul_const,
        setIntegral_const, smul_eq_mul] at h11
      linarith
    have h11 := discrim_le_zero h10
    rw [discrim] at h11
    nlinarith
  have h7 : ∫ ω in Aᶜ, q ω ∂m ≤ C + e - (c - η) * ((C - e - 2 * ε * (1 + ε) * B) / (1 + ε) ^ 2) := by
    have := mul_le_mul_of_nonneg_left h2 hcη.le
    linarith
  have h8 : m.real univ = m.real A + m.real Aᶜ := (measureReal_add_measureReal_compl hA).symm
  rw [h8]
  refine add_le_add ?_ (Real.le_sqrt_of_sq_le (h6.trans (mul_le_mul_of_nonneg_left h7 hB0)))
  rw [le_div_iff₀ hcη]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector
end
