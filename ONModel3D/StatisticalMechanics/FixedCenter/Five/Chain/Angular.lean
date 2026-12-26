module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain.Integral
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Order
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Split.Cross

/-! Conditional entropy along the ordered segment for the two tilted angular
tables. The coefficient is independent of the dimension and of the exponent in
the full interval from one to two. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain

open Set MeasureTheory Transport Split
open Heat (truncated regular_truncated)

/-- The conditional form of velocity.md (1), with the cost truncation of rate.md. -/
theorem angular (D : ℝ) : ∃ C : ℝ, 0 < C ∧
    ∀ {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {u v : E → V} {J : E → ℝ},
    Network u v J D → ∀ {d}, Box d → ∀ {τ : ℝ} {t : E → ℝ}, τ ≤ 1 → (∀ e, |t e| ≤ τ) →
    ∀ {ℓ k h s : ℝ}, 1 ≤ ℓ → ℓ ≤ 2 → 1 ≤ k → 0 < h → h ≤ 1 → s ∈ Icc 0 1 →
    ∀ {π}, IsOptimal (law d (plus u v J t d)) (law d (minus u v J t d))
      (cost (truncated h)) π →
    let ρ := π.map (point s)
    let m := density d (base u v J d)
    ρ ≪ volume ∧ (∀ᵐ x ∂ρ, x ∈ Icc 0 d) ∧
    Integrable (fun x => Real.log (volumeDensity ρ x / m x)) ρ ∧
      (∫ x, Real.log (volumeDensity ρ x / m x) ∂ρ) ≤
        D * τ ^ 2 * Fintype.card V + s * (1 - s) * C * allowance u v J d ℓ k h π := by
  obtain ⟨C, hC, hbound⟩ := Angular.slope_lipschitz D
  refine ⟨coefficient D C, coefficient_pos D hC.le, ?_⟩
  intro V E _ _ _ u v J hn d hd τ t hτ ht ℓ k h s hl hl' hk hh _ hs π ho
  have hlip : SlopeBound u v J C := hbound hn
  have hwp := plus_weight u v hn.strength t d
  have hwq := minus_weight u v hn.strength t d
  have hP := hwp.prob hd
  have hQ := hwq.prob hd
  have hp := hwp.hasDensity hd
  have hq := hwq.hasDensity hd
  have hm := (base_weight u v J d).hasDensity hd
  have hc := regular_truncated hh
  have hr := regular hp hq hc.toSmooth hc.curvature hc.bound ho
  have hcross := normalize_cross hd hwp hwq (plus_cross u v hn.strength t d)
  have hord := hr.ordered hp hq hcross hc.toSmooth ho
  obtain ⟨hi, he⟩ := hr.entropy_le hp hq hc.toSmooth ho hs hm.continuousOn hm.pos
  exact ⟨(hr.segment hp hq hc.toSmooth ho hs).1, ho.toIsPlan.ae_point_mem hp hq hs, hi,
    he.trans (hlip.integral_chord hn hC.le hd hτ ht hl hl' hk hh hs ho.toIsPlan hord)⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Chain
