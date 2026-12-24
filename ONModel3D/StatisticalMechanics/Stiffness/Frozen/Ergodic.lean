module

public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Identify
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Transfer
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gaussian
import ONModel3D.StatisticalMechanics.PhaseDiagram.Conditioning
import Mathlib.Probability.ConditionalProbability
import Mathlib.Tactic.Linarith

/-! The states selected by a homogeneous field are ergodic under lattice
translations. In a positive field an invariant event of positive probability
gives a stationary conditional law at a bounded cost, hence the same Gibbs
state. Lazy averages of an observable then converge to its mean. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen

open scoped Classical Topology InnerProductSpace
open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField
open QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Recovery
open Sign (height foot upper height_upper foot_signs)

variable {N : ℕ+} {β H : ℝ} {e u : Spin N} {Λ : Finset Site}
  {ν : ProbabilityMeasure (SpinConfiguration N)} {σ τ : SpinConfiguration N}

open Infrared

/-- Events invariant under all translations are trivial. -/
def IsErgodicLaw (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ E : Set (SpinConfiguration N), MeasurableSet E →
    (∀ a : Site, ∀ᵐ σ ∂ν.toMeasure, (shift a σ ∈ E ↔ σ ∈ E)) →
      ν.toMeasure E = 0 ∨ ν.toMeasure E = 1

theorem shell_card_pos (r : ℕ) : (1:ℝ) ≤ ((box (r+1) \ box r).card : ℝ) := by
  have h : (box (r+1) \ box r).Nonempty := by
    refine ⟨fun _ => (r:ℤ) + 1, Finset.mem_sdiff.mpr ⟨?_, fun hm => ?_⟩⟩
    · rw [Pressure.box_mem_iff]
      intro i
      push_cast
      omega
    · have := (Pressure.box_mem_iff _ _).mp hm 0
      omega
  exact_mod_cast h.card_pos

/-- In a positive field the unique stationary Gibbs state is ergodic. -/
theorem ergodic_of_unique (ht : IsTranslationInvariant ν) (hg : IsFieldGibbs β e H ν)
    (hu : ∀ μ, IsTranslationInvariant μ → IsFieldGibbs β e H μ → μ = ν) : IsErgodicLaw ν := by
  intro E hE hinv
  by_cases h0 : ν.toMeasure E = 0
  · exact .inl h0
  right
  have hcp : IsProbabilityMeasure (ProbabilityTheory.cond ν.toMeasure E) :=
    ProbabilityTheory.cond_isProbabilityMeasure h0
  let κ : ProbabilityMeasure (SpinConfiguration N) := ⟨ProbabilityTheory.cond ν.toMeasure E, hcp⟩
  have hκ (B : Set (SpinConfiguration N)) :
      κ.toMeasure B = (ν.toMeasure E)⁻¹ * ν.toMeasure (E ∩ B) :=
    ProbabilityTheory.cond_apply hE ν.toMeasure B
  have hs : IsTranslationInvariant κ := by
    intro a
    refine ⟨(continuous_shift a).measurable, Measure.ext fun B hB => ?_⟩
    change κ.toMeasure.map (shift a) B = κ.toMeasure B
    rw [Measure.map_apply (continuous_shift a).measurable hB, hκ, hκ]
    suffices h : ν.toMeasure (E ∩ shift a ⁻¹' B) = ν.toMeasure (E ∩ B) by rw [h]
    rw [← (ht a).measure_preimage (hE.inter hB).nullMeasurableSet]
    refine measure_congr ?_
    filter_upwards [hinv a] with σ hσ
    exact and_congr_left' hσ.symm
  have hreal : 0 < ν.toMeasure.real E := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have hsurf : SurfaceBound κ ν := by
    refine ⟨-Real.log (ν.toMeasure.real E), fun r F hF hp _ => ?_⟩
    have hi : Integrable F ν.toMeasure := hF.integrable_of_hasCompactSupport (.of_compactSpace _)
    have h1 : (∫ σ, F σ ∂κ.toMeasure) ≤ (ν.toMeasure.real E)⁻¹ * ∫ σ, F σ ∂ν.toMeasure := by
      change (∫ σ, F σ ∂((ν.toMeasure E)⁻¹ • ν.toMeasure.restrict E)) ≤ _
      rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hi (ae_of_all _ hp))
        (inv_nonneg.mpr hreal.le)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg hp))
    rw [← Real.exp_log (inv_pos.mpr hreal), Real.log_inv]
    refine Real.exp_le_exp.mpr (le_mul_of_one_le_right ?_ (shell_card_pos r))
    exact neg_nonneg.mpr (Real.log_nonpos hreal.le measureReal_le_one)
  have he := hu κ hs (fieldGibbs_of_surface hsurf hs hg)
  have h1 := hκ E
  rw [he, Set.inter_self, ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)] at h1
  exact h1

theorem IsSelectedState.ergodic (hν : IsSelectedState β e H ν) (hβ : 0 < β) : IsErgodicLaw ν := by
  rcases hν.strength.eq_or_lt with h0 | hH
  · subst h0
    have hz := (zeroState_iff hβ e ν).mp
      ⟨hν.stationary, isFieldGibbs_zero.mp hν.gibbs, hν.mean rfl⟩
    exact (ergodic_of_pure hν.stationary (hz ▸ zeroState_pure hβ e)).2.2
  · have h := (selectsPhases (hν.dimension hH)).positive β hβ e H hH
    exact ergodic_of_unique hν.stationary hν.gibbs fun μ ht hg =>
      ((h μ).mp ⟨ht, hg⟩).trans ((h ν).mp ⟨hν.stationary, hν.gibbs⟩).symm

theorem IsErgodicLaw.ae_constant (he : IsErgodicLaw ν) {g : SpinConfiguration N → ℝ}
    (hg : Measurable g) (hi : ∀ a, ∀ᵐ σ ∂ν.toMeasure, g (shift a σ) = g σ) :
    ∃ c, ∀ᵐ σ ∂ν.toMeasure, g σ = c := by
  refine exists_eventuallyEq_const_of_forall_separating (f := g) MeasurableSet ?_
  intro E hE
  have h (a) : ∀ᵐ σ ∂ν.toMeasure, shift a σ ∈ g ⁻¹' E ↔ σ ∈ g ⁻¹' E := by
    filter_upwards [hi a] with σ hσ
    simp only [Set.mem_preimage, hσ]
  rcases he (g ⁻¹' E) (hg hE) h with h0 | h1
  · right
    apply ae_iff.mpr
    simp only [not_not]
    exact h0
  · left
    apply ae_iff.mpr
    change ν.toMeasure (g ⁻¹' E)ᶜ = 0
    rw [prob_compl_eq_one_sub (hg hE), h1, tsub_self]

/-- Lazy averages of a square integrable function converge to its mean. -/
theorem IsErgodicLaw.tendsto_markov (he : IsErgodicLaw ν) (ht : IsTranslationInvariant ν)
    (F : C(SpinConfiguration N, ℝ)) :
    Tendsto (fun n : ℕ => (markov ht ^ n) (ContinuousMap.toLp 2 ν.toMeasure ℝ F)) atTop
      (𝓝 (ContinuousMap.toLp 2 ν.toMeasure ℝ
        (ContinuousMap.const _ (∫ σ, F σ ∂ν.toMeasure)))) := by
  let f := ContinuousMap.toLp 2 ν.toMeasure ℝ F
  let u (c : ℝ) := ContinuousMap.toLp (E := ℝ) 2 ν.toMeasure ℝ (ContinuousMap.const _ c)
  have hu (c : ℝ) : u c =ᵐ[ν.toMeasure] fun _ => c :=
    ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν.toMeasure (ContinuousMap.const _ c)
  obtain ⟨g, hg, hlim, hproj⟩ := exists_markov_limit ht f
  obtain ⟨c, hc⟩ := he.ae_constant (Lp.stronglyMeasurable g).measurable
    (invariant_of_markov_fixed ht hg)
  have hone (k : Lp ℝ 2 ν.toMeasure) : ⟪k, u 1⟫_ℝ = ∫ σ, k σ ∂ν.toMeasure := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hu 1] with σ hσ
    rw [Real.inner_apply, hσ, mul_one]
  have hm := hproj _ (markov_const ht 1)
  change ⟪g, u 1⟫_ℝ = ⟪f, u 1⟫_ℝ at hm
  rw [hone, hone, integral_congr_ae (show g =ᵐ[ν.toMeasure] fun _ => c from hc), integral_const,
    probReal_univ, one_smul, integral_congr_ae (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
      ν.toMeasure F)] at hm
  have heq : g = u c := Lp.ext ((show g =ᵐ[ν.toMeasure] fun _ => c from hc).trans (hu c).symm)
  rw [← hm]
  rw [heq] at hlim
  exact hlim

theorem IsErgodicLaw.exists_subseq (he : IsErgodicLaw ν) (ht : IsTranslationInvariant ν)
    (f : Source N) : ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ᵐ σ ∂ν.toMeasure,
      Tendsto (fun n => couple (laplace (potential (u n) f)) σ) atTop
        (𝓝 (Infrared.centered ν f σ)) := by
  have hlim := he.tendsto_markov ht (observable f)
  simp_rw [markov_pow_observable] at hlim
  obtain ⟨u, hu, hl⟩ := (tendstoInMeasure_of_tendsto_Lp hlim).exists_seq_tendsto_ae
  refine ⟨u, hu, ?_⟩
  have ha (n : ℕ) : ContinuousMap.toLp 2 ν.toMeasure ℝ (observable ((heat ^ (u n)) f))
      =ᵐ[ν.toMeasure] couple ((heat ^ (u n)) f) := ContinuousMap.coeFn_toLp _ _
  have hb := ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) ν.toMeasure
    (ContinuousMap.const (SpinConfiguration N) (∫ σ, couple f σ ∂ν.toMeasure))
  filter_upwards [hl, ae_all_iff.mpr ha, hb] with σ hσ hea heb
  rw [show (∫ σ, observable f σ ∂ν.toMeasure) = ∫ σ, couple f σ ∂ν.toMeasure from rfl, heb,
    ContinuousMap.const_apply] at hσ
  simp only [laplace_potential, couple_sub, Infrared.centered]
  exact tendsto_const_nhds.sub (hσ.congr' (Eventually.of_forall hea))

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Frozen
end
