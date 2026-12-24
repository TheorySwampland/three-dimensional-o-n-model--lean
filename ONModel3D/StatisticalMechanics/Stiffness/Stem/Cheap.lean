module

public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tame
import ONModel3D.StatisticalMechanics.Stiffness.Stem.Price
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Laws with a bounded density against a Gibbs state, such as the state under an
event. A reading with an exponential moment has a mean which is at most the
logarithm of the density and of the moment. Hence the costs of the amplitudes
stay uniformly integrable on the average over large sets, continuity/stem.md
section 2. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem

open MeasureTheory ProbabilityTheory
open Color (amplitude)
open scoped InnerProductSpace ENNReal

variable {N : ℕ+} {β K : ℝ} {ν P : ProbabilityMeasure (SpinConfiguration N)} {p : SpinSpace N}

/-- The law has a density of at most exp K against the state. -/
def IsCheap (ν : ProbabilityMeasure (SpinConfiguration N)) (K : ℝ)
    (P : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  P.toMeasure ≤ ENNReal.ofReal (Real.exp K) • ν.toMeasure

theorem IsCheap.absolutelyContinuous (h : IsCheap ν K P) : P.toMeasure ≪ ν.toMeasure :=
  (Measure.absolutelyContinuous_of_le h).trans (Measure.smul_absolutelyContinuous)

theorem IsCheap.lintegral_le (h : IsCheap ν K P) (F : SpinConfiguration N → ℝ≥0∞) :
    ∫⁻ σ, F σ ∂P.toMeasure ≤ ENNReal.ofReal (Real.exp K) * ∫⁻ σ, F σ ∂ν.toMeasure :=
  (lintegral_mono' h le_rfl).trans_eq (lintegral_smul_measure _ _)

theorem IsCheap.integral_le (h : IsCheap ν K P) {F : SpinConfiguration N → ℝ} (hF : Continuous F)
    (h0 : ∀ σ, 0 ≤ F σ) : ∫ σ, F σ ∂P.toMeasure ≤ Real.exp K * ∫ σ, F σ ∂ν.toMeasure := by
  have hi : Integrable F ν.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hF.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ h0) hF.aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (Real.exp_pos K).le, ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) (h.lintegral_le _)
  exact ((hasFiniteIntegral_iff_ofReal (ae_of_all _ h0)).mp hi.2).ne

/-- The state under an event. -/
def under (ν : ProbabilityMeasure (SpinConfiguration N)) (A : Set (SpinConfiguration N))
    (hA : 0 < ν.toMeasure.real A) : ProbabilityMeasure (SpinConfiguration N) :=
  ⟨ν.toMeasure[|A], cond_isProbabilityMeasure fun h => by simp [measureReal_def, h] at hA⟩

theorem isCheap_under {A : Set (SpinConfiguration N)} (hA : 0 < ν.toMeasure.real A)
    (h : Real.exp (-K) ≤ ν.toMeasure.real A) : IsCheap ν K (under ν A hA) := by
  change (ν.toMeasure A)⁻¹ • ν.toMeasure.restrict A ≤ _
  have h1 : (ν.toMeasure A)⁻¹ ≤ ENNReal.ofReal (Real.exp K) := by
    rw [ENNReal.inv_le_iff_inv_le, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos K), ← Real.exp_neg]
    exact ENNReal.ofReal_le_of_le_toReal h
  refine Measure.le_iff.mpr fun s _ => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  exact mul_le_mul' h1 (Measure.restrict_apply_le _ _)

theorem integral_under {A : Set (SpinConfiguration N)} (hA : 0 < ν.toMeasure.real A)
    (F : SpinConfiguration N → ℝ) : ∫ σ in A, F σ ∂ν.toMeasure =
      ν.toMeasure.real A * ∫ σ, F σ ∂(under ν A hA).toMeasure := by
  change _ = _ * ∫ σ, F σ ∂((ν.toMeasure A)⁻¹ • ν.toMeasure.restrict A)
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv, ← mul_assoc]
  change _ = ν.toMeasure.real A * (ν.toMeasure.real A)⁻¹ * _
  rw [mul_inv_cancel₀ hA.ne', one_mul]

/-- A reading with an exponential moment is integrable, and its mean is at most
the logarithm of the moment. -/
theorem integral_le_of_exp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} (hX : AEStronglyMeasurable X μ) (h0 : ∀ ω, 0 ≤ X ω) {b : ℝ}
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (X ω)) ∂μ ≤ ENNReal.ofReal (Real.exp b)) :
    Integrable X μ ∧ ∫ ω, X ω ∂μ ≤ b := by
  have he : AEStronglyMeasurable (fun ω => Real.exp (X ω)) μ := Real.continuous_exp.comp_aestronglyMeasurable hX
  have hi : Integrable (fun ω => Real.exp (X ω)) μ :=
    ⟨he, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => (Real.exp_pos _).le)).mpr
      (h.trans_lt ENNReal.ofReal_lt_top)⟩
  have hX' : Integrable X μ := hi.mono' hX (ae_of_all _ fun ω => by
    rw [Real.norm_of_nonneg (h0 ω)]
    linarith only [Real.add_one_le_exp (X ω)])
  refine ⟨hX', ?_⟩
  have h1 : ∫ ω, Real.exp (X ω) ∂μ ≤ Real.exp b := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => (Real.exp_pos _).le) he]
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos b).le h
  have h2 : ∫ ω, X ω ∂μ ≤ ∫ ω, (Real.exp (-b) * Real.exp (X ω) + (b - 1)) ∂μ := by
    refine integral_mono hX' ((hi.const_mul _).add (integrable_const _)) fun ω => ?_
    have h3 := Real.add_one_le_exp (-b + X ω)
    rw [Real.exp_add] at h3
    simp only
    linarith only [h3]
  rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at h2
  have h4 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-b)).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h4
  linarith only [h2, h4]

/-- The part of the costs above a high level under a cheap law. -/
theorem exists_cheap_excess (hN : 2 ≤ N.val) (hβ : 0 ≤ β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ (ν P : ProbabilityMeasure (SpinConfiguration N)) (K : ℝ), IsGibbsState β ν →
      IsCheap ν K P → ∀ p : SpinSpace N, ‖p‖ = 1 → ∀ S : Finset Site,
        (∀ x, Integrable (fun σ => max (toll (amplitude p σ) x - T) 0) P.toMeasure) ∧
          ∑ x ∈ S, ∫ σ, max (toll (amplitude p σ) x - T) 0 ∂P.toMeasure ≤ 2 * (K + δ * S.card) := by
  obtain ⟨T, hT, h⟩ := exists_excess (N := N) hN hβ hδ
  refine ⟨T, hT, fun ν P K hν hP p hp S => ?_⟩
  have key (S : Finset Site) := integral_le_of_exp (μ := P.toMeasure) (b := K + δ * S.card)
    (X := fun σ => ∑ x ∈ S, 1 / 2 * max (toll (amplitude p σ) x - T) 0)
    (Finset.measurable_sum _ fun x _ => (((measurable_toll p x).sub_const T).max
      measurable_const).const_mul _).aestronglyMeasurable
    (fun σ => Finset.sum_nonneg fun x _ => by positivity) (by
      refine (hP.lintegral_le _).trans ((mul_le_mul_right (h ν hν p hp S) _).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (Real.exp_pos K).le, Real.exp_add])
  have hi (x : Site) : Integrable (fun σ => max (toll (amplitude p σ) x - T) 0) P.toMeasure := by
    have h1 := (key {x}).1.const_mul 2
    refine h1.congr (ae_of_all _ fun σ => ?_)
    simp only [Finset.sum_singleton]
    ring
  refine ⟨hi, ?_⟩
  have h1 := (key S).2
  rw [integral_finsetSum _ fun x _ => (hi x).const_mul _] at h1
  simp only [integral_const_mul, ← Finset.mul_sum] at h1
  linarith only [h1]

/-- The mean costs under a cheap law, averaged over a set. -/
theorem exists_cheap_toll (hN : 2 ≤ N.val) (hβ : 0 ≤ β) : ∃ T : ℝ, 0 ≤ T ∧
    ∀ (ν P : ProbabilityMeasure (SpinConfiguration N)) (K : ℝ), IsGibbsState β ν →
      IsCheap ν K P → ∀ p : SpinSpace N, ‖p‖ = 1 → ∀ S : Finset Site,
        (∀ x, Integrable (fun σ => toll (amplitude p σ) x) P.toMeasure) ∧
          ∑ x ∈ S, ∫ σ, toll (amplitude p σ) x ∂P.toMeasure ≤ T * S.card + 2 * K := by
  obtain ⟨T, hT, h⟩ := exists_cheap_excess (N := N) hN hβ one_pos
  refine ⟨T + 2, by positivity, fun ν P K hν hP p hp S => ?_⟩
  obtain ⟨h1, h2⟩ := h ν P K hν hP p hp S
  have h3 (x : Site) (σ : SpinConfiguration N) :
      toll (amplitude p σ) x ≤ max (toll (amplitude p σ) x - T) 0 + T := by
    linarith only [le_max_left (toll (amplitude p σ) x - T) 0]
  have hi (x : Site) : Integrable (fun σ => toll (amplitude p σ) x) P.toMeasure :=
    ((h1 x).add (integrable_const T)).mono' (measurable_toll p x).aestronglyMeasurable
      (ae_of_all _ fun σ => by
        rw [Real.norm_of_nonneg (toll_unit hp σ x)]
        exact h3 x σ)
  refine ⟨hi, ?_⟩
  have h4 : ∑ x ∈ S, ∫ σ, toll (amplitude p σ) x ∂P.toMeasure ≤
      ∑ x ∈ S, (∫ σ, max (toll (amplitude p σ) x - T) 0 ∂P.toMeasure + T) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h5 := integral_mono (hi x) ((h1 x).add (integrable_const T)) (h3 x)
    rwa [integral_add' (h1 x) (integrable_const T), integral_const, probReal_univ, one_smul] at h5
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h4
  linarith only [h2, h4]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Stem
end
