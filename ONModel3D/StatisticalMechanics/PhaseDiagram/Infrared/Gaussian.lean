module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Gradient
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Green
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Projection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Gaussian domination on the infinite lattice, for any finite number
of components and any translation-ergodic Gibbs state. The source need
not have total sum zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ : ProbabilityMeasure (SpinConfiguration N)}

/-- Taking the minimum with the limiting exponential supplies an integrable
majorant. No uniform bound on the observables is needed. -/
theorem exponential_bound_of_limit {ι : Type*} {l : Filter ι} [NeBot l]
    [IsCountablyGenerated l] {A : ι → SpinConfiguration N → ℝ} {B : SpinConfiguration N → ℝ}
    (hc : ∀ i, Continuous (A i)) (hd : Continuous B)
    (hl : ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun i => A i σ) l (𝓝 (B σ)))
    {c : ℝ} (h : ∀ i, (∫ σ, Real.exp (A i σ) ∂μ.toMeasure) ≤ c) :
    (∫ σ, Real.exp (B σ) ∂μ.toMeasure) ≤ c := by
  let F (i : ι) (σ : SpinConfiguration N) := min (Real.exp (A i σ)) (Real.exp (B σ))
  have hf (i : ι) : Continuous (F i) := (hc i).rexp.min hd.rexp
  have ht : Tendsto (fun i => ∫ σ, F i σ ∂μ.toMeasure) l
      (𝓝 (∫ σ, Real.exp (B σ) ∂μ.toMeasure)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun σ => Real.exp (B σ))
      (Eventually.of_forall fun i => (hf i).aestronglyMeasurable) ?_
      (hd.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
    · refine Eventually.of_forall fun i => ae_of_all _ fun σ => ?_
      have hp : 0 < F i σ := lt_min (Real.exp_pos _) (Real.exp_pos _)
      rw [Real.norm_of_nonneg hp.le]
      exact min_le_right _ _
    · filter_upwards [hl] with σ hσ
      simpa only [min_self] using hσ.rexp.min
        (tendsto_const_nhds (x := Real.exp (B σ)) (f := l))
  apply le_of_tendsto ht
  exact Eventually.of_forall fun i =>
    (integral_mono ((hf i).integrable_of_hasCompactSupport (.of_compactSpace _))
      ((hc i).rexp.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun _ => min_le_left _ _)).trans (h i)

theorem centered_exponential_bound (he : IsErgodicGibbsState β μ) (hβ : 0 < β)
    (f : Source N) (t : ℝ) :
    (∫ σ, Real.exp (t * centered μ f σ) ∂μ.toMeasure) ≤
      Real.exp (t^2 * (greenForm f / β) / 2) := by
  obtain ⟨u,_,hu⟩ := exists_centered_subseq he f
  refine exponential_bound_of_limit (l := atTop)
    (A := fun n σ => t * couple (laplace (potential (u n) f)) σ)
    (fun _ => continuous_const.mul (continuous_couple _))
    (continuous_const.mul (continuous_centered μ f)) ?_ ?_
  · exact hu.mono fun σ hσ => hσ.const_mul t
  · intro n
    refine (laplace_exponential_bound he.2.1 he.1 hβ _ t).trans (Real.exp_le_exp.mpr ?_)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (cost_potential_le _ _) hβ.le)
        (sq_nonneg _)) (by norm_num)

theorem centered_second_moment (he : IsErgodicGibbsState β μ) (hβ : 0 < β) (f : Source N) :
    (∫ σ, centered μ f σ ^ 2 ∂μ.toMeasure) ≤ greenForm f / β :=
  second_moment_of_exponential_bound (continuous_centered μ f) (div_nonneg (greenForm_nonneg f) hβ.le)
    (centered_exponential_bound he hβ f)

theorem centered_even_moment (he : IsErgodicGibbsState β μ) (hβ : 0 < β)
    (f : Source N) (n : ℕ) :
    (∫ σ, centered μ f σ ^ (2*n) ∂μ.toMeasure) ≤
      ((2*n).factorial : ℝ) * Real.exp (1/2) * (greenForm f / β)^n :=
  even_moment_of_exponential_bound (continuous_centered μ f) (div_nonneg (greenForm_nonneg f) hβ.le)
    (centered_exponential_bound he hβ f) n

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared
end
