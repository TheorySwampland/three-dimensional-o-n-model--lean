module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Ahead
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Report.Law

/-! The law of the records as a weight on the tree: its mass, the means over the blocks, and
the weak maximal inequality for the posterior means. See the section on short segments in
non-gaussianity/positive/prune.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen

open MeasureTheory Finset Report

variable {V Ω : Type} {K k l : ℕ} [MeasurableSpace Ω] {P : Protocol V K} {q : V → Ω → ℝ}
  {μ : Measure Ω} {ξ : Record K}

/-- The law of the records. -/
abbrev prior (P : Protocol V K) (q : V → Ω → ℝ) (μ : Measure Ω) : Record K → ℝ :=
  P.law q μ fun _ _ => 1

theorem prior_nonneg (hq : Regular q μ) (ξ : Record K) : 0 ≤ prior P q μ ξ :=
  P.law_nonneg hq (fun _ _ => zero_le_one) ξ

theorem mean_indicator (A : Record K → Prop) [DecidablePred A] :
    P.mean q μ (fun ξ => if A ξ then 1 else 0) = ∑ ξ with A ξ, prior P q μ ξ := by
  rw [P.mean_law, Finset.sum_filter]
  exact Finset.sum_congr rfl fun ξ _ => mul_ite_zero _ _ _ |>.trans (by rw [mul_one])

variable [IsProbabilityMeasure μ]

theorem sum_prior_pos (hq : Regular q μ) (k : ℕ) (ξ : Record K) :
    0 < ∑ ξ' ∈ block k ξ, prior P q μ ξ' := by
  have h : ∑ ξ' ∈ block k ξ, prior P q μ ξ' = (∑ ξ' ∈ block k ξ, P.mass q μ K ξ') / 2 ^ K := by
    simp only [prior, Protocol.law, Protocol.mass, one_mul, Finset.sum_div]
  rw [h]
  exact div_pos (P.sum_mass_pos hq k ξ) (by positivity)

/-- A sum over a block is the conditional mean times the mass of the block. -/
theorem sum_prior_mul (hq : Regular q μ) (k : ℕ) (X : Record K → ℝ) (ξ : Record K) :
    ∑ ξ' ∈ block k ξ, prior P q μ ξ' * X ξ' = P.cond q μ k (fun ξ _ => X ξ) ξ *
      ∑ ξ' ∈ block k ξ, prior P q μ ξ' := by
  simpa only [one_mul] using P.sum_law_mul (G := fun _ _ => 1) hq k X ξ

theorem mean_eq (hq : Regular q μ) (X : Record K → ℝ) (ξ : Record K) :
    P.mean q μ X = P.cond q μ 0 (fun ξ _ => X ξ) ξ := P.total_eq hq _ ξ

theorem sum_prior (hq : Regular q μ) : ∑ ξ, prior P q μ ξ = 1 := by
  have h := P.mean_law (q := q) (μ := μ) fun _ => 1
  simp only [mul_one] at h
  rw [← h, mean_eq hq _ fun _ => true, P.cond_const hq]

/-- The prior mean of a posterior mean. -/
theorem mean_cond (hq : Regular q μ) {G : Ω → ℝ} (hG : Integrable G μ) (k : ℕ) :
    P.mean q μ (P.cond q μ k fun _ => G) = ∫ ω, G ω ∂μ := by
  rw [mean_eq hq _ fun _ => true, P.cond_cond hq (Nat.zero_le k), P.cond_posterior hq hG]
  simp [Protocol.mass_zero, Protocol.like_zero]

open scoped Classical in
/-- The posterior means of a nonnegative function exceed a level with small probability. -/
theorem maximal_exp (hq : Regular q μ) {G : Ω → ℝ} (hG : ∀ ω, 0 ≤ G ω) (hi : Integrable G μ)
    (s : ℝ) : s * P.mean q μ (fun ξ => if ∃ l ≤ K, s ≤ P.cond q μ l (fun _ => G) ξ then 1 else 0) ≤
      ∫ ω, G ω ∂μ := by
  rw [mean_indicator, ← mean_cond (P := P) hq hi K, P.mean_law]
  refine weak_maximal (M := fun k => P.cond q μ k fun _ => G) (prior_nonneg hq)
    (fun ξ => P.cond_nonneg hq fun _ => hG) (fun k => P.known_cond) fun k hk ξ => ?_
  rw [sum_prior_mul hq, sum_prior_mul hq, P.cond_cond hq hk, P.cond_cond hq le_rfl]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen
end
