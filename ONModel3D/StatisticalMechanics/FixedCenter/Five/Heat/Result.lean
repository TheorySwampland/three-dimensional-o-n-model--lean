module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Order

/-! The Gaussian cost and integrated prediction bounds of `centerstep/heat.md` (6)
and (1), conditional on the data common to the two tilted tables. -/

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
variable [DecidableEq ι]

/-- Heat cost decrease at a positive noise scale, before averaging over the
common data. -/
theorem cost_drop (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsOptimal μ ν (cost c) π) (hσ : 0 < σ) :
    (∫ u, cost c u ∂π) - heatCost μ ν c σ ≤
      σ ^ 2 * (2 * k * (∫ u, cost c u ∂π) + J) / 2 :=
  cost_drop_of_orderedFlow hd hp hq hSp hSq hc hB hJ hπ
    (orderedFlow_of_smooth (smooth_order ι) hd hp hq h hc) hσ

/-- The squared prediction loss after a Gaussian reading of an interpolated pair
is controlled by the slope budget times the noise variance. -/
theorem loss_le_of_bound (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsOptimal μ ν (cost c) π) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) ≤
      σ ^ 2 * (2 * k * (∫ u, cost c u ∂π) + J) :=
  loss_le_of_smooth (smooth_order ι) hd hp hq h hSp hSq hc hB hJ hπ hσ

/-- Form with the individual derivative and marginal charge bounds. -/
theorem loss_le (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : Smooth c) (hc0 : c 0 = 0) (hc1 : deriv c 0 = 0)
    (hc2 : ∀ t, deriv (deriv c) t ≤ 1) (hL : ∀ t, |deriv c t| ≤ L)
    (hk : 0 ≤ k) (ha : ContinuousOn a (Icc 0 d)) (hb : ContinuousOn b (Icc 0 d))
    (hub : ∀ x ∈ Icc 0 d, ∀ y ∈ Icc 0 d, y ≤ x → ∀ v ∈ Icc (0 : E) (fun _ => L),
      (∑ i, v i * (Sp x i - Sq y i)) ≤ k * (∑ i, (v i)^2) + a x + b y)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsOptimal μ ν (cost c) π) (hσ : 0 < σ) :
    (∫ s in (0 : ℝ)..1, loss π c σ s) ≤
      σ ^ 2 * (2 * k * (∫ u, cost c u ∂π) + J) :=
  loss_le_of_bound hd hp hq h hSp hSq ⟨hc, hc0, hc1, hc2, hL⟩
    ⟨hk, ha, hb, hub⟩ hJ hπ hσ

theorem cost_drop_plan (hd : ∀ i, 0 < d i) (hp : HasDensity (Icc 0 d) p μ)
    (hq : HasDensity (Icc 0 d) q ν) (h : Cross (Icc 0 d) p q)
    (hSp : LogSlope d p Sp) (hSq : LogSlope d q Sq)
    (hc : RegularCost c L) (hB : SlopeBound d Sp Sq L k a b)
    (hJ : (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ J)
    (hπ : IsOptimal μ ν (cost c) π) (hσ : 0 < σ)
    (hρ : IsOptimal (observed μ id σ) (observed ν id σ) (cost c) ρ) :
    (∫ u, cost c u ∂π) - (∫ u, cost c u ∂ρ) ≤
      σ ^ 2 * (2 * k * (∫ u, cost c u ∂π) + J) / 2 := by
  rw [← heatCost_eq hρ]
  exact cost_drop hd hp hq h hSp hSq hc hB hJ hπ hσ

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Heat
end
