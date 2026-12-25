module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Prune.Pair
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Posterior

/-! The posterior law of a protocol as a measure, and the correlation inequalities for it. See
the clocks in non-gaussianity/positive/active.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} [MeasurableSpace Ω] {K k : ℕ} {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ η : Record K} {F G : Ω → ℝ}

/-- The posterior law after the first `k` reports. -/
def posterior (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) (k : ℕ) (ξ : Record K) :
    Measure Ω := μ.tilted fun ω => Real.log (P.like q k ξ ω)

theorem known_posterior : Known k (posterior P q μ k) := fun ξ ξ' h => by
  have h1 (ω : Ω) : P.like q k ξ ω = P.like q k ξ' ω := P.known_like ω ξ ξ' h
  simp only [posterior, h1]

theorem integral_posterior (hq : Regular q μ) (F : Ω → ℝ) :
    ∫ ω, F ω ∂(posterior P q μ k ξ) = (P.mass q μ k ξ)⁻¹ * ∫ ω, P.like q k ξ ω * F ω ∂μ := by
  rw [posterior, integral_tilted, ← integral_const_mul]
  simp only [Real.exp_log (P.like_pos hq k ξ _), smul_eq_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Protocol.mass]
  ring

variable [IsProbabilityMeasure μ]

theorem probability_posterior (hq : Regular q μ) : IsProbabilityMeasure (posterior P q μ k ξ) := by
  refine isProbabilityMeasure_tilted ?_
  simp only [Real.exp_log (P.like_pos hq k ξ _)]
  exact P.integrable_like hq k ξ

theorem cond_eq_posterior (hq : Regular q μ) (hF : Integrable F μ) :
    P.cond q μ k (fun _ => F) ξ = ∫ ω, F ω ∂(posterior P q μ k ξ) := P.cond_tilted hq hF k ξ

omit [IsProbabilityMeasure μ] in
/-- The correlation inequalities hold for the posterior law. -/
theorem correlated_posterior (hq : Regular q μ) (h : Correlated q μ F G) (P : Protocol V K)
    (k : ℕ) (ξ : Record K) : Correlated q (posterior P q μ k ξ) F G := by
  classical
  intro A w hw hw'
  let B := univ.image P.site
  let v (x : V) (t : ℝ) : ℝ := (if x ∈ A then w x t else 1) * if x ∈ B then P.weight k ξ x t else 1
  have h1 (ω : Ω) : ∏ x ∈ A ∪ B, v x (q x ω) = P.like q k ξ ω * ∏ x ∈ A, w x (q x ω) := by
    rw [Finset.prod_mul_distrib, P.like_weight, mul_comm]
    congr 1
    · rw [Finset.prod_ite_mem, Finset.union_inter_cancel_right]
    · rw [Finset.prod_ite_mem, Finset.union_inter_cancel_left]
  have h2 := h (A ∪ B) v (fun x => by
    refine Continuous.mul ?_ ?_
    · split_ifs
      · exact hw x
      · exact continuous_const
    · split_ifs
      · exact P.weight_continuous k ξ x
      · exact continuous_const) fun x t ht => by
    refine mul_pos ?_ ?_
    · split_ifs
      · exact hw' x t ht
      · exact one_pos
    · split_ifs
      · exact P.weight_pos k ξ x (abs_le.mpr ht)
      · exact one_pos
  simp only [h1, mul_assoc] at h2
  simp only [integral_posterior hq]
  have h3 := mul_le_mul_of_nonneg_left h2 (mul_self_nonneg (P.mass q μ k ξ)⁻¹)
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
