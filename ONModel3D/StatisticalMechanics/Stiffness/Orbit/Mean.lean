module

public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Turn
public import ONModel3D.StatisticalMechanics.Stiffness.Orbit.Control
public import Mathlib.Probability.Kernel.Condexp

/-! Conditional means given a σ-algebra on a compact space, evaluated at every
point. Products of weighted conditional means carry pairings along the orbits
of a one-parameter group, continuity/orbit-score.md, section 3, (7) and (8). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit

open Filter MeasureTheory ProbabilityTheory Set
open scoped BoundedContinuousFunction

section Basic

variable {Ω : Type*} (m : MeasurableSpace Ω) [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]
  (ν : Measure Ω) [IsProbabilityMeasure ν]

/-- The mean given the σ-algebra `m`, evaluated at every point. -/
def cond (F : Ω → ℝ) (ω : Ω) : ℝ := ∫ σ, F σ ∂condExpKernel ν m ω

variable [TopologicalSpace Ω]

/-- The weighted conditional mean after a turn. -/
def ctilt (T : Turn Ω) (E F : Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ := T.tilt E (condExpKernel ν m ω) F t

/-- Pairings with functions of `m` are carried along the orbits by the product
of the weighted conditional means. -/
def IsBalanced (T : Turn Ω) (E D : Ω → ℝ) : Prop :=
  ∀ (t : ℝ) (F : Ω → ℝ), Measurable[m] F → (∃ c, ∀ σ, |F σ| ≤ c) →
    ∫ ω, F (T.move t ω) * (ctilt m ν T E D t ω * ctilt m ν T E (fun _ => 1) t ω) ∂ν =
      ∫ ω, F ω * D ω ∂ν

end Basic

variable {Ω : Type*} [TopologicalSpace Ω] {T : Turn Ω} {E F G D X : Ω → ℝ}

theorem exists_bound [CompactSpace Ω] (hF : Continuous F) : ∃ c, 0 ≤ c ∧ ∀ σ, |F σ| ≤ c := by
  obtain ⟨c, hc⟩ := (isCompact_univ (X := Ω)).exists_bound_of_continuousOn hF.continuousOn
  exact ⟨max c 0, le_max_right _ _, fun σ => (hc σ (mem_univ σ)).trans (le_max_left _ _)⟩

theorem continuous_shifted (hF : Continuous F) (hE : Continuous E) (t : ℝ) :
    Continuous fun σ => F (T.move t σ) * Real.exp (E (T.move t σ) - E σ) :=
  (T.continuous_weight hF hE).comp (continuous_const.prodMk continuous_id)

omit [TopologicalSpace Ω] in
theorem integrable_bounded {mΩ : MeasurableSpace Ω} {ν : Measure Ω} [IsFiniteMeasure ν]
    (hF : Measurable F) {c : ℝ} (hc : ∀ σ, |F σ| ≤ c) : Integrable F ν :=
  (integrable_const c).mono' hF.aestronglyMeasurable (ae_of_all _ hc)

variable {m : MeasurableSpace Ω} [CompactSpace Ω] [mΩ : MeasurableSpace Ω] [BorelSpace Ω]
  [StandardBorelSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]

omit [CompactSpace Ω] in
theorem measurable_cond (hF : Continuous F) : Measurable[m] (cond m ν F) :=
  (hF.stronglyMeasurable.integral_condExpKernel).measurable

omit [CompactSpace Ω] [BorelSpace Ω] in
theorem ctilt_eq (t : ℝ) (ω : Ω) : ctilt m ν T E F t ω =
    cond m ν (fun σ => F (T.move t σ) * Real.exp (E (T.move t σ) - E σ)) ω := rfl

omit [CompactSpace Ω] in
theorem measurable_ctilt (hF : Continuous F) (hE : Continuous E) (t : ℝ) :
    Measurable[m] (ctilt m ν T E F t) := measurable_cond (continuous_shifted hF hE t)

omit [TopologicalSpace Ω] [CompactSpace Ω] [BorelSpace Ω] in
theorem abs_cond_le {c : ℝ} (hc : ∀ σ, |F σ| ≤ c) (ω : Ω) : |cond m ν F ω| ≤ c := by
  have h := norm_integral_le_of_norm_le_const (μ := condExpKernel ν m ω) (f := F) (C := c)
    (ae_of_all _ hc)
  simpa [cond] using h

omit [BorelSpace Ω] in
theorem exists_bound_ctilt (hF : Continuous F) (hE : Continuous E) (t : ℝ) :
    ∃ c, 0 ≤ c ∧ ∀ ω, |ctilt m ν T E F t ω| ≤ c := by
  obtain ⟨c, h0, hc⟩ := exists_bound (continuous_shifted (T := T) hF hE t)
  exact ⟨c, h0, abs_cond_le hc⟩

theorem ctilt_one_pos (hE : Continuous E) (t : ℝ) (ω : Ω) : 0 < ctilt m ν T E (fun _ => 1) t ω :=
  T.tilt_pos hE t

/-- A function of `m` pairs with an observable through the conditional mean. -/
theorem integral_mul_cond (hm : m ≤ mΩ) (hF : Measurable[m] F) (hb : ∃ c, ∀ σ, |F σ| ≤ c)
    (hG : Continuous G) : ∫ ω, F ω * cond m ν G ω ∂ν = ∫ ω, F ω * G ω ∂ν := by
  obtain ⟨c, hc⟩ := hb
  have hi : Integrable G ν := Turn.integrable_continuous hG
  have h1 := condExp_mul_of_stronglyMeasurable_left (μ := ν) hF.stronglyMeasurable
    (hi.bdd_mul (hF.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ hc)) hi
  rw [← integral_condExp hm (f := fun ω => F ω * G ω)]
  refine integral_congr_ae ?_
  filter_upwards [h1, condExp_ae_eq_integral_condExpKernel hm hi] with ω h2 h3
  change _ = (ν[F * G | m]) ω
  rw [h2, Pi.mul_apply, h3]
  rfl

theorem integral_cond (hm : m ≤ mΩ) (hG : Continuous G) : ∫ ω, cond m ν G ω ∂ν = ∫ ω, G ω ∂ν := by
  simpa using integral_mul_cond (F := fun _ => 1) hm measurable_const ⟨1, by simp⟩ hG

omit [BorelSpace Ω] [StandardBorelSpace Ω] in
/-- Bounded functions of `m` with the same pairings are equal almost everywhere. -/
theorem ae_eq_of_pairing (hm : m ≤ mΩ) (hF : Measurable[m] F) (hG : Measurable[m] G)
    (hFb : ∃ c, ∀ σ, |F σ| ≤ c) (hGb : ∃ c, ∀ σ, |G σ| ≤ c)
    (h : ∀ A : Ω → ℝ, Measurable[m] A → (∃ c, ∀ σ, |A σ| ≤ c) →
      ∫ ω, A ω * F ω ∂ν = ∫ ω, A ω * G ω ∂ν) : F =ᵐ[ν] G := by
  obtain ⟨c, hc⟩ := hFb
  obtain ⟨d, hd⟩ := hGb
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm
    (fun s _ _ => (integrable_bounded (hF.mono hm le_rfl) hc).integrableOn)
    (fun s _ _ => (integrable_bounded (hG.mono hm le_rfl) hd).integrableOn) (fun s hs _ => ?_)
    hF.stronglyMeasurable.aestronglyMeasurable hG.stronglyMeasurable.aestronglyMeasurable
  have h1 := h (s.indicator fun _ => 1) (measurable_const.indicator hs)
    ⟨1, fun σ => by by_cases hσ : σ ∈ s <;> simp [hσ]⟩
  rw [← integral_indicator (hm s hs), ← integral_indicator (hm s hs)]
  convert h1 using 2 <;> · funext ω; by_cases hω : ω ∈ s <;> simp [hω]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Orbit
end
