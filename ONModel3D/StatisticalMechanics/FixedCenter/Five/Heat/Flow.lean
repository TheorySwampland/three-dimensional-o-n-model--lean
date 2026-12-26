module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Continuity
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Dual
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The heat-flow cost bound in `centerstep/heat.md` (5) and (6). At each scale
a fixed supporting dual gives the required one-sided derivative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat

open MeasureTheory ProbabilityTheory Set Transport

variable {ι : Type} [Fintype ι] {d : ι → ℝ} {σ L k J : ℝ}
    {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π ρ : Measure ((ι → ℝ) × (ι → ℝ))} {p q a b : (ι → ℝ) → ℝ}
    {Sp Sq : (ι → ℝ) → ι → ℝ} {c : ℝ → ℝ}
local notation "E" => (ι → ℝ)
local notation "P" => ((ι → ℝ) × (ι → ℝ))

/-- The order facts used for the convolved laws and their posteriors. -/
structure OrderedFlow (μ ν : Measure E) (c : ℝ → ℝ) : Prop where
  optimal : ∀ σ : ℝ, 0 < σ →
    ∃ ρ, IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ ∧ ∀ᵐ u ∂ρ, u.2 ≤ u.1
  posterior : ∀ σ : ℝ, 0 < σ → OrderedPost μ ν σ

variable [DecidableEq ι]

theorem heat_supported (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J) (hπ : IsPlan μ ν π)
    (ho : OrderedFlow μ ν c) (hσ : 0 < σ) :
    SupportedAt (heatCost μ ν c) σ ((-σ) * (2 * k * (∫ u, cost c u ∂π) + J)) := by
  have := probability_observed μ measurable_id σ
  have := probability_observed ν measurable_id σ
  have hi := first_moment_compact isCompact_Icc (hp.ae_mem measurableSet_Icc)
  have hj := first_moment_compact isCompact_Icc (hq.ae_mem measurableSet_Icc)
  obtain ⟨ρ, hρ, hle⟩ := ho.optimal σ hσ
  obtain ⟨φ, ψ, h⟩ := exists_dual_univ (integrable_observed measurable_id hi σ)
    (integrable_observed measurable_id hj σ) hc.lipschitz_cost hρ
  refine ⟨_, _, (dual_deriv h hi hj hσ hρ.toIsPlan).2, (heatCost_eq_dual hρ h hi hj).symm,
    fun t _ => dualValue_le_heatCost hc.lipschitz_cost h hi hj t, ?_⟩
  refine le_trans ?_ (variation_bound hd hp hq hSp hSq hc hB hσ (ho.posterior σ hσ)
    hρ.toIsPlan hle h)
  have hb := heatCost_le_plan hc hπ (hp.ae_mem measurableSet_Icc)
    (hq.ae_mem measurableSet_Icc) hσ hρ
  rw [heatCost_eq hρ] at hb
  exact mul_le_mul_of_nonpos_left
    (add_le_add (mul_le_mul_of_nonneg_left hb (mul_nonneg zero_le_two hB.nonneg)) hJ)
    (neg_nonpos.mpr hσ.le)

theorem cost_drop_of_orderedFlow (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J) (hπ : IsOptimal μ ν (cost c) π)
    (ho : OrderedFlow μ ν c) (hσ : 0 < σ) :
    (∫ u, cost c u ∂π) - heatCost μ ν c σ ≤
      σ ^ 2 * (2 * k * (∫ u, cost c u ∂π) + J) / 2 := by
  let B := 2 * k * (∫ u, cost c u ∂π) + J
  have hi := first_moment_compact isCompact_Icc (hp.ae_mem measurableSet_Icc)
  have hj := first_moment_compact isCompact_Icc (hq.ae_mem measurableSet_Icc)
  have hcont := continuousOn_heatCost hc hi hj hπ fun s hs =>
    ⟨_, (ho.optimal s hs).choose_spec.1⟩
  have hdif (x : ℝ) : HasDerivAt (fun t => -(t ^ 2 * B / 2)) ((-x) * B) x := by
    refine (((((hasDerivAt_pow 2 x).mul_const B).div_const 2).neg).congr_deriv ?_)
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h := sub_le_of_supported hσ (hcont.mono Icc_subset_Ici_self) hdif
    (fun _ hx => heat_supported hd hp hq hSp hSq hc hB hJ hπ.toIsPlan ho hx.1)
  rw [heatCost_zero hπ] at h
  change _ ≤ σ ^ 2 * B / 2
  linarith only [h]

theorem loss_of_orderedFlow (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J) (hπ : IsOptimal μ ν (cost c) π)
    (ho : OrderedFlow μ ν c) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) ≤
      σ ^ 2 * (2 * k * (∫ u, cost c u ∂π) + J) := by
  obtain ⟨ρ, hρ, _⟩ := ho.optimal σ hσ
  have h1 := cost_drop_of_orderedFlow hd hp hq hSp hSq hc hB hJ hπ ho hσ
  have h2 := loss_le_cost_drop_box hc hπ.toIsPlan
    (hp.ae_mem measurableSet_Icc) (hq.ae_mem measurableSet_Icc) hσ hρ
  rw [heatCost_eq hρ] at h1
  exact (div_le_div_iff_of_pos_right (zero_lt_two : (0 : ℝ) < 2)).mp (h2.trans h1)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
