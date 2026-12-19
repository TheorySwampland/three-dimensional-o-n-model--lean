module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Comparison

/-! A Gibbs law that attains the one-component plus magnetization at every
site is unique and pure, with competitors drawn from all Gibbs laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open QFTModel.ONModel3D.StatisticalMechanics.Ising
open QFTModel.ONModel3D.Ising (spinEquiv spinEquiv_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (BoxConfig boxExteriorSpin boxExteriorWeight boxExteriorExpectation boxExteriorWeight_eq_bonds
    boxBondTarget plusBoxBonds plusMagnetizationLimit boxExpectation localSpin)

variable {β : ℝ} {r : ℕ} {S : Finset Site} {ν μ : ProbabilityMeasure (SpinConfiguration 1)}

private def spinSum (S : Finset Site) : C(Pattern 1 S, ℝ) where
  toFun η := ∑ i, (η i).val 0
  continuous_toFun := by
    apply continuous_finsetSum
    intro i _
    have h : Continuous fun η : Pattern 1 S => (η i).val :=
      continuous_subtypeVal.comp (continuous_apply i)
    exact (PiLp.continuous_apply 2 (fun _ : Fin 1 => ℝ) 0).comp h

private theorem spinSum_gap {η ξ : ↥S → Bool} (h : η ≤ ξ) (hne : η ≠ ξ) :
    2 ≤ spinSum S (patternEquiv S ξ) - spinSum S (patternEquiv S η) := by
  let z (b : Bool) : ℝ := if b then 1 else -1
  have hz (η : ↥S → Bool) : spinSum S (patternEquiv S η) = ∑ i, z (η i) := by
    exact Finset.sum_congr rfl fun i _ => spinEquiv_apply (η i)
  rw [hz, hz, ← Finset.sum_sub_distrib]
  have hd (i : ↥S) : 0 ≤ z (ξ i) - z (η i) := by
    have hl := h i
    cases ha : η i <;> cases hb : ξ i <;> simp [ha,hb,z] at hl ⊢
    exact ((by decide : ¬ true ≤ false) hl).elim
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
  have hj : 2 ≤ z (ξ i) - z (η i) := by
    have hl := h i
    cases ha : η i <;> cases hb : ξ i
    · exact (hi (ha.trans hb.symm)).elim
    · norm_num [z]
    · rw [ha,hb] at hl
      exact ((by decide : ¬ true ≤ false) hl).elim
    · exact (hi (ha.trans hb.symm)).elim
  exact hj.trans (Finset.single_le_sum (fun i _ => hd i) (Finset.mem_univ _))

/-- Compensating by the sum of the observed spins makes every bounded
cylinder observation increasing. -/
private theorem corrected_mono (F : C(Pattern 1 S, ℝ)) :
    Monotone fun η => (F + ‖F‖ • spinSum S) (patternEquiv S η) := by
  intro η ξ h
  by_cases he : η = ξ
  · exact he ▸ le_rfl
  have hj := mul_le_mul_of_nonneg_left (spinSum_gap h he) (norm_nonneg F)
  have h₁ := le_trans (le_abs_self _) (F.norm_coe_le_norm (patternEquiv S η))
  have h₂ := le_trans (neg_le_abs _) (F.norm_coe_le_norm (patternEquiv S ξ))
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  linarith only [h₁,h₂,hj]

private theorem readings_corrected (ν : ProbabilityMeasure (SpinConfiguration 1))
    (F : C(Pattern 1 S, ℝ)) :
    readings ν (observe (F + ‖F‖ • spinSum S)) =
      readings ν (observe F) + ‖F‖ * ∑ i : ↥S, readings ν (siteProbe i.val) := by
  change (∫ σ, observe F σ + ‖F‖ * (∑ i : ↥S, siteProbe i.val σ) ∂ν.toMeasure) = _
  have hi (i : ↥S) : Integrable (siteProbe i.val) ν.toMeasure :=
    (siteProbe i.val).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [integral_add ((observe F).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_finsetSum _ (fun i _ => hi i)).const_mul _), integral_const_mul,
    integral_finsetSum _ (fun i _ => hi i)]
  rfl

theorem eq_of_dominated_of_means
    (hd : ∀ (S : Finset Site) (F : C(Pattern 1 S, ℝ)), (Monotone fun η => F (patternEquiv S η)) →
      readings ν (observe F) ≤ readings μ (observe F))
    (hm : ∀ x, readings μ (siteProbe x) ≤ readings ν (siteProbe x)) : ν = μ := by
  have hle (S : Finset Site) (F : C(Pattern 1 S, ℝ)) :
      readings ν (observe F) ≤ readings μ (observe F) := by
    have h := hd S _ (corrected_mono F)
    rw [readings_corrected, readings_corrected] at h
    exact le_of_add_le_add_right (h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => hm i.val) (norm_nonneg F))))
  apply ext_of_observe
  intro S F
  refine (hle S F).antisymm ?_
  have h := hle S (-F)
  change (∫ σ, -(observe F σ) ∂ν.toMeasure) ≤ ∫ σ, -(observe F σ) ∂μ.toMeasure at h
  rwa [integral_neg, integral_neg, neg_le_neg_iff] at h

theorem abs_reading_le_spontaneous (hβ : 0 ≤ β) (hg : IsGibbsState β ν) (x : Site) :
    |readings ν (siteProbe x)| ≤ spontaneousMagnetization 1 β := by
  have h := norm_magnetization_le_plus hβ (gibbs_translate hg x)
  rw [norm_magnetization_eq, integral_shift_siteProbe, add_zero] at h
  rw [spontaneousMagnetization_eq_plus hβ]
  exact h

theorem maximal_unique (hβ : 0 ≤ β) (hν : IsGibbsState β ν) (hμ : IsGibbsState β μ)
    (hn : ∀ x, readings ν (siteProbe x) = spontaneousMagnetization 1 β)
    (hm : ∀ x, readings μ (siteProbe x) = spontaneousMagnetization 1 β) : ν = μ := by
  obtain ⟨ρ,hρ,hd⟩ := exists_dominating_gibbs hβ
  have hu (x) := (le_abs_self _).trans (abs_reading_le_spontaneous hβ hρ x)
  exact (eq_of_dominated_of_means (hd ν hν) (fun x => (hu x).trans_eq (hn x).symm)).trans
    (eq_of_dominated_of_means (hd μ hμ) (fun x => (hu x).trans_eq (hm x).symm)).symm

theorem unique_gibbs_one_of_zero (hβ : 0 ≤ β) (hz : spontaneousMagnetization 1 β = 0) :
    {ν : ProbabilityMeasure (SpinConfiguration 1) | IsGibbsState β ν}.Subsingleton := by
  have he (μ : ProbabilityMeasure (SpinConfiguration 1)) (hg : IsGibbsState β μ) (x : Site) :
      readings μ (siteProbe x) = spontaneousMagnetization 1 β := by
    rw [hz]
    exact abs_nonpos_iff.mp ((abs_reading_le_spontaneous hβ hg x).trans_eq hz)
  exact fun μ hμ ν hν => maximal_unique hβ hμ hν (he μ hμ) (he ν hν)

theorem unique_gibbs_one_of_le (hβ : 0 ≤ β) (hle : β ≤ criticalBeta 1) :
    {ν : ProbabilityMeasure (SpinConfiguration 1) | IsGibbsState β ν}.Subsingleton := by
  apply unique_gibbs_one_of_zero hβ
  exact le_antisymm ((monotoneOn_spontaneousMagnetization_one hβ criticalBeta_one_pos.le
    hle).trans_eq spontaneousMagnetization_one_critical) (spontaneousMagnetization_mem_Icc 1 β).1

theorem classify_one_of_le (hβ : 0 ≤ β) (hle : β ≤ criticalBeta 1) :
    ∃ phase : MagnetizationSphere 1 β → ProbabilityMeasure (SpinConfiguration 1),
      ClassifiesPhases β phase :=
  classify_of_unique (unique_gibbs_one_of_le hβ hle)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
