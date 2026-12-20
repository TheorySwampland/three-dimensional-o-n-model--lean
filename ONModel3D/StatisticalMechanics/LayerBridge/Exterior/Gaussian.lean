module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Projection
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Difference
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Reading

/-! The scalar polynomial bound on a torus controls every signed
gradient source. Passage to an isotropic limit uses only continuous
finite tests, os/vector/surface.md, lines 107–120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram XY.Current

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {Q : Spin N → ℝ} {C : ℝ}

open Infrared PolynomialField

theorem gradient_torus (hQ : Continuous Q) (hc : 0 ≤ C) (hb : PolynomialField.Bound β Q C)
    {k : ℕ} (E : Finset LatticeBond) (w : LatticeBond → ℝ)
    (hi : Set.InjOn (dyadicProjection k) (E.image Prod.fst : Set Site)) :
    (∫ σ, Real.exp (difference Q E w σ) ∂(torusState N β (dyadicProjection k)).toMeasure) ≤
      Real.exp (C * (∑ e ∈ E, (w e)^2) / 2) := by
  obtain ⟨f,hf,he,hs⟩ := exists_gradient_source E hi w
  have ht (η : PeriodicConfig N (DyadicTorus k)) :
      difference Q E w (extendPeriod (dyadicProjection k) η) =
        ∑ y, f y * Q (η y) :=
    (hs (fun y => Q (η y))).symm
  rw [torusState,integral_periodLaw _ _ (continuous_difference hQ E w).rexp]
  simp only [ht]
  exact (hb.zero_mean f hf).trans (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he hc) (by norm_num)))

theorem gradient_limit (hQ : IsPolynomial Q) (hβ : 0 < β)
    (ht : Tendsto (fun k => torusState N β (dyadicProjection k)) atTop (𝓝 μ)) :
    ∃ C : ℝ, 0 < C ∧ GradientBound μ Q C := by
  obtain ⟨D,hD,hb⟩ := hQ.dominated hβ
  have hc : 0 < D+1 := add_pos_of_nonneg_of_pos hD zero_lt_one
  refine ⟨D+1,hc,fun E w => ?_⟩
  let G : C(SpinConfiguration N,ℝ) :=
    ⟨fun σ => Real.exp (difference Q E w σ), (continuous_difference hQ.continuous E w).rexp⟩
  have h := (ProbabilityMeasure.continuous_integral_continuousMap G).continuousAt.tendsto.comp ht
  refine le_of_tendsto h ?_
  filter_upwards [eventually_injOn_dyadic (E.image Prod.fst)] with k hi
  exact gradient_torus hQ.continuous hc.le (hb.mono (le_add_of_nonneg_right zero_le_one)) E w hi

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
