module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.FixedBound
import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.BoxApprox
import ONModel3D.StatisticalMechanics.PhaseDiagram.PolynomialField.Polynomial

/-! The even cube and the full cube in continuity/marginal.md, lines 29–42.
The same polynomial approximates the single-site test on both cubes.
Its domination constant is fixed before taking the large-cube limit. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}
    {Q W : Spin N → ℝ}

theorem tendsto_even_cube_of_dominated (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hQ : Continuous Q) (hd : PolynomialField.Dominated β Q) :
    Tendsto (fun a => ∫ σ, |blockReading (evenCube a) Q σ - boxMean a Q σ| ∂μ.toMeasure)
      atTop (𝓝 0) := by
  obtain ⟨D, _, h⟩ := exists_fixed_abs_bound hQ hd
  have hs := Periodic.tendsto_inv_side
  have hu := ((hs.add hs).const_mul D).sqrt
  rw [add_zero, mul_zero, Real.sqrt_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => integral_nonneg fun _ => abs_nonneg _)
    (fun a => h (evenCube_card a) (Periodic.cube_card a) μ ht hg)

theorem tendsto_even_cube (hβ : 0 < β) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hW : Continuous W) :
    Tendsto (fun a => ∫ σ, |blockReading (evenCube a) W σ - boxMean a W σ| ∂μ.toMeasure)
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun _ =>
    hb.trans_le (integral_nonneg fun _ => abs_nonneg _), ?_⟩
  intro ε hε
  obtain ⟨Q, hd, hq⟩ := PolynomialField.exists_approximation hβ hW
    (show 0 < ε / 4 by positivity)
  have hu := tendsto_even_cube_of_dominated ht hg Q.continuous hd
  filter_upwards [hu.eventually (gt_mem_nhds (half_pos hε))] with a ha
  have hi {F : Spin N → ℝ} (hf : Continuous F) :
      Integrable (fun σ => |blockReading (evenCube a) F σ - boxMean a F σ|) μ.toMeasure :=
    ((continuous_blockReading _ hf).sub (continuous_boxMean _ hf)).abs.integrable_of_hasCompactSupport
      (.of_compactSpace _)
  calc
    _ ≤ ∫ σ, |blockReading (evenCube a) Q σ - boxMean a Q σ| + ε / 2 ∂μ.toMeasure := by
      refine integral_mono (hi hW) ((hi Q.continuous).add (integrable_const _)) ?_
      intro σ
      have he : |blockReading (evenCube a) Q σ - blockReading (evenCube a) W σ| ≤ ε / 4 := by
        rw [blockReading_evenCube, blockReading_evenCube]
        exact abs_boxMean_sub_le a hq (fun x => σ (x + x))
      rw [abs_sub_comm] at he
      have hl := (abs_sub_le (blockReading (evenCube a) W σ) (blockReading (evenCube a) Q σ)
        (boxMean a W σ)).trans (add_le_add he
          ((abs_sub_le _ (boxMean a Q σ) _).trans (add_le_add le_rfl (abs_boxMean_sub_le a hq σ))))
      dsimp only [Pi.add_apply]
      linarith only [hl]
    _ < ε := by
      rw [integral_add (hi Q.continuous) (integrable_const _), integral_const,
        probReal_univ, one_smul]
      exact (add_lt_add_left ha _).trans_eq (add_halves ε)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
end
