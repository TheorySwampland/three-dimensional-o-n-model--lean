module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.MarkCompare
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.SampleLimit
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Iterated

/-! Remove the bias of the sampled conditional logarithm, continuity/quenched.md,
lines 80–94. The window is fixed when the rate first tends to zero.
Both comparisons inside a finite torus use its actual marked marginal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace Quenched

namespace Perturbation

variable {N : ℕ+} (P : Perturbation N) {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

theorem tendsto_sample_sub_mark
    (hc : ∀ W : Spin N → ℝ, Continuous W →
      Tendsto (fun a => ∫ σ, |conditional β (box a) W σ - boxMean a W σ|
        ∂μ.toMeasure) atTop (𝓝 0))
    (hβ : 0 < β)
    (hn : Tendsto n l atTop) (hs : ∀ i, Valid (rate (n i)) P.c) (x : ℝ) (j : Fin 3)
    (hu : Tendsto (fun i => P.state β (dyadicProjection (outer (n i))) (hs i) x) l (𝓝 μ)) :
    Tendsto (fun p : ℕ × ι =>
      P.sample β (dyadicProjection (outer (n p.2))) (rate (n p.2)) x j
        (P.logMark β (box p.1) (some j)) -
      P.c j * ∫ σ, P.logMark β (box p.1) (some j) σ
        ∂(P.state β (dyadicProjection (outer (n p.2))) (hs p.2) x).toMeasure)
      (Filter.curry atTop l) (𝓝 0) := by
  obtain ⟨B,_,_,hm⟩ := P.exists_bounds x
  let W := P.factor (some j)
  have hw : Continuous W := P.continuous_factor _
  have he := P.tendsto_sample_sub_box hn hs hβ x j hw (Real.exp_pos _)
    (P.factor_mem hm (some j)) hm
  have hc := (tendsto_integral_iterated hu
    (F := fun a σ => |conditional β (box a) W σ - boxMean a W σ|)
    (fun a => ((continuous_conditional β (box a) hw).sub (continuous_boxMean a hw)).abs)
    (hc W hw)).const_mul
    (Real.exp (4*B) * P.c j / Real.exp (-B) + P.c j / Real.exp (-B))
  rw [mul_zero] at hc
  have hh := hc.add he.norm
  rw [norm_zero,add_zero] at hh
  refine squeeze_zero_norm (fun p => ?_) hh
  exact (norm_le_norm_sub_add _ _).trans
    (add_le_add_left (show _ ≤ _ from by
      rw [Real.norm_eq_abs]
      exact P.abs_mark_compare_le β _ x (hs p.2) (rate_pos _) hm j (box p.1) p.1) _)

end Perturbation

end Quenched

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
