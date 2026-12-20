module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.FixedCost
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Transfer
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul

/-! Fixed block differences under any stationary Gibbs law, as in
continuity/marginal.md, lines 7–42. The parameter selected for the two
blocks cancels after transferring the exponential estimate. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory StatMech.FrontierA

variable {N : ℕ+} {β : ℝ} {Q : Spin N → ℝ}

theorem exists_fixed_bound (hc : Continuous Q) (hd : PolynomialField.Dominated β Q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a r : ℕ} {A R : Finset Site},
      A.card = isingDyadicSide a ^ 3 → R.card = isingDyadicSide r ^ 3 →
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ →
        IsGibbsState β μ →
        (∫ σ, (blockReading A Q σ - blockReading R Q σ)^2 ∂μ.toMeasure) ≤
          D * ((isingDyadicSide a : ℝ)⁻¹ + (isingDyadicSide r : ℝ)⁻¹) := by
  obtain ⟨C, hC, hcost⟩ := exists_fixed_cost hc hd
  refine ⟨8 * C, by positivity, ?_⟩
  intro a r A R hA hR μ ht hg
  obtain ⟨t, hpos, he⟩ := hcost hA hR
  let F := fun σ => t * (blockReading A Q σ - blockReading R Q σ)^2
  have hf : Continuous F :=
    (((continuous_blockReading A hc).sub (continuous_blockReading R hc)).pow 2).const_mul t
  have hs : DependsOn F (↑(A ∪ R) : Set Site) := by
    intro σ τ h
    have ha : blockReading A Q σ = blockReading A Q τ :=
      dependsOn_blockReading A Q fun x hx => h x (Finset.mem_union_left _ hx)
    have hr : blockReading R Q σ = blockReading R Q τ :=
      dependsOn_blockReading R Q fun x hx => h x (Finset.mem_union_right _ hx)
    simp only [F, ha, hr]
  let d := C * ((isingDyadicSide a : ℝ)⁻¹ + (isingDyadicSide r : ℝ)⁻¹)
  have hu : (∫ σ, F σ ∂μ.toMeasure) ≤ 8 * (t * d) := by
    refine integral_le_of_torus_exponential ht hg hf hs (fun _ => mul_nonneg hpos.le
      (sq_nonneg _)) (by unfold d; positivity) ?_
    filter_upwards [he] with k hk
    simp only [F, ← Finset.mul_sum]
    exact hk
  unfold F at hu
  rw [integral_const_mul] at hu
  apply le_of_mul_le_mul_left _ hpos
  exact hu.trans_eq (by unfold d; ring)

theorem exists_fixed_abs_bound (hc : Continuous Q) (hd : PolynomialField.Dominated β Q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {a r : ℕ} {A R : Finset Site},
      A.card = isingDyadicSide a ^ 3 → R.card = isingDyadicSide r ^ 3 →
      ∀ μ : ProbabilityMeasure (SpinConfiguration N), IsTranslationInvariant μ →
        IsGibbsState β μ →
        (∫ σ, |blockReading A Q σ - blockReading R Q σ| ∂μ.toMeasure) ≤
          Real.sqrt (D * ((isingDyadicSide a : ℝ)⁻¹ + (isingDyadicSide r : ℝ)⁻¹)) := by
  obtain ⟨D, hD, h⟩ := exists_fixed_bound hc hd
  refine ⟨D, hD, ?_⟩
  intro a r A R hA hR μ ht hg
  have hf : Continuous (fun σ => |blockReading A Q σ - blockReading R Q σ|) :=
    ((continuous_blockReading A hc).sub (continuous_blockReading R hc)).abs
  have hsq : ConvexOn ℝ Set.univ (fun x : ℝ => x^2) := even_two.convexOn_pow
  refine Real.le_sqrt_of_sq_le (le_trans ?_ (h hA hR μ ht hg))
  simpa only [sq_abs] using hsq.map_integral_le (continuous_id.pow 2).continuousOn isClosed_univ
    (μ := μ.toMeasure) (ae_of_all _ fun _ => Set.mem_univ _)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hf.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
