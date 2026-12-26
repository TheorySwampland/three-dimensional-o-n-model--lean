module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Posterior.Approximation
public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Compact

/-! The same displacement approximation works for every plan with the prescribed
marginals. Cost errors can therefore be estimated before optimizing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation

open MeasureTheory Set

variable {ι : Type*} [Fintype ι] {K : Set (ι → ℝ)} {c : ℝ → ℝ}
  {μ ν : Measure (ι → ℝ)} [IsProbabilityMeasure μ]
local notation "E" => (ι → ℝ)

private theorem integral_estimate {s ε : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hc : Continuous c)
    (hK : IsCompact K) (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ K)
    (h : ∀ z ∈ K ×ˢ K, ∀ i : ι, |s * f (z.1 i - z.2 i) - c (z.1 i - z.2 i)| ≤ ε)
    {π : Measure (E × E)} (hπ : IsPlan μ ν π) :
    |s * (∫ z, cost f z ∂π) - ∫ z, cost c z ∂π| ≤ Fintype.card ι * ε := by
  have := hπ.probability
  have hf' := hπ.integrable hK hμ hν (continuous_cost hf).continuousOn
  have hc' := hπ.integrable hK hμ hν (continuous_cost hc).continuousOn
  rw [← integral_const_mul, ← integral_sub (hf'.const_mul _) hc', ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := Fintype.card ι * ε) ?_).trans_eq
    (by rw [probReal_univ, mul_one])
  filter_upwards [hπ.ae_prod hμ hν] with z hz
  simp only [Real.norm_eq_abs, cost, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => h z hz i)

/-- A smooth cost approximates the integrated cost for all plans, up to a common
positive scalar. Its normalized curvature is in `(0,1]` on all of `ℝ`. -/
theorem exists_uniform (hc : ConvexOn ℝ univ c) (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ K) {ε : ℝ} (he : 0 < ε) :
    ∃ (f : ℝ → ℝ) (H s : ℝ), 0 < s ∧ Smooth f ∧ (∀ x, deriv (deriv f) x ≤ 1) ∧
      (∀ x, |deriv f x| ≤ H) ∧ ∀ π, IsPlan μ ν π →
        |s * (∫ z, cost f z ∂π) - ∫ z, cost c z ∂π| ≤ Fintype.card ι * ε := by
  let D (i : ι) (z : E × E) := z.1 i - z.2 i
  have hd (i : ι) : Continuous (D i) :=
    ((continuous_apply i).comp continuous_fst).sub ((continuous_apply i).comp continuous_snd)
  have hD : IsCompact (⋃ i, D i '' (K ×ˢ K)) :=
    isCompact_iUnion fun i => (hK.prod hK).image (hd i)
  obtain ⟨f, H, s, hs, hf, hb, hsl, hclose⟩ := exists_smooth hc hD he
  refine ⟨f, H, s, hs, hf, hb, hsl, fun π hπ => integral_estimate hf.contDiff.continuous
    (continuous_of_convex hc) hK hμ hν (fun z hz i => ?_) hπ⟩
  exact hclose _ (mem_iUnion.mpr ⟨i, mem_image_of_mem _ hz⟩)

variable [IsProbabilityMeasure ν]

/-- Every positive tolerance admits an ordered plan that minimizes the original
cost up to twice the approximation error. -/
theorem exists_approximate (hc : ConvexOn ℝ univ c) (hK : IsCompact K)
    (hμ : ∀ᵐ x ∂μ, x ∈ K) (hν : ∀ᵐ y ∂ν, y ∈ K) {ε : ℝ} (he : 0 < ε)
    (hord : ∀ {f : ℝ → ℝ} {H : ℝ} {π : Measure (E × E)}, IsOptimal μ ν (cost f) π →
      Smooth f → (∀ x, deriv (deriv f) x ≤ 1) → (∀ x, |deriv f x| ≤ H) →
        ∀ᵐ z ∂π, z.2 ≤ z.1) :
    ∃ π : ProbabilityMeasure (E × E), IsPlan μ ν π.toMeasure ∧
      (∀ᵐ z ∂π.toMeasure, z.2 ≤ z.1) ∧ ∀ ρ, IsPlan μ ν ρ →
        (∫ z, cost c z ∂π.toMeasure) ≤ (∫ z, cost c z ∂ρ) + 2 * Fintype.card ι * ε := by
  obtain ⟨f, H, s, hs, hf, hb, hsl, hclose⟩ := exists_uniform hc hK hμ hν he
  obtain ⟨π, hπ⟩ := exists_optimal (cost f) hK hμ hν hf.contDiff_cost.continuous.continuousOn
  refine ⟨⟨π, hπ.toIsPlan.probability⟩, hπ.toIsPlan, hord hπ hf hb hsl, fun ρ hρ => ?_⟩
  change (∫ z, cost c z ∂π) ≤ _
  linarith only [(abs_sub_le_iff.mp (hclose π hπ.toIsPlan)).2,
    (abs_sub_le_iff.mp (hclose ρ hρ)).1, mul_le_mul_of_nonneg_left (hπ.minimal ρ hρ) hs.le]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Transport.Approximation
end
