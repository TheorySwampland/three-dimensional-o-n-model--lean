module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Definition
public import ONModel3D.StatisticalMechanics.Boundary

/-! Uniqueness implies the common limit uniformly over all deterministic
boundaries. Both the boundary and the extension use the same spin,
as in the definition of the window law. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window

open Filter MeasureTheory
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem uniform (hu : ∀ μ, IsGibbsState β μ → μ = ν) : UniformLimit β ν := by
  intro S F ε hε
  let r : ℕ × SpinConfiguration N → ℕ := Prod.fst
  let l := comap r atTop
  have hΩ (T : Finset Site) : ∀ᶠ i in l, T ⊆ box (r i) :=
    tendsto_comap.eventually (eventually_subset_box T)
  have ht : Tendsto (fun i : ℕ × SpinConfiguration N =>
      windowMean F (updateLaw β (box (r i)) i.2)) l (𝓝 (windowMean F ν)) :=
    tendsto_windowMean_of_common tendsto_const_nhds hΩ (fun i x => (i.2 x).val)
      Prod.snd F.continuous.measurable F.norm_coe_le_norm (fun μ hμ => congrArg _ (hu μ hμ))
  filter_upwards [eventually_comap.mp (Metric.tendsto_nhds.mp ht ε hε)] with R hR τ
  have h := hR (R,τ) rfl
  change dist (∫ σ, observe F σ ∂(updateLaw β (box R) τ).toMeasure) (windowMean F ν) < ε at h
  rw [Real.dist_eq,integral_updateLaw] at h
  exact h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Window
