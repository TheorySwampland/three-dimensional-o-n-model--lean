module

public import ONModel3D.StatisticalMechanics.LayerChain.Logarithm
public import ONModel3D.StatisticalMechanics.LayerChain.Cube
public import ONModel3D.StatisticalMechanics.LayerChain.RootLimit
public import ONModel3D.StatisticalMechanics.LayerChain.Comparison

/-! Uniformly rooted finite chains converge to the unique stationary Gibbs
law, center-plane/short.md, (1) and lines 22–24. The chain occupies a box
of radius 2n+1 while the root ranges over the concentric box of radius n. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerChain

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ρ : ProbabilityMeasure (SpinConfiguration N)}

def approximation (k : Fin 3) (r : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) :
    ProbabilityMeasure (SpinConfiguration N) :=
  (cubeStack k (r+1) ht hg hz).law (2*(r+1))

theorem approximation_bound (k : Fin 3) (r : ℕ) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ) (H : SpinConfiguration N → ℝ)
    (hc : Continuous H) (hd : DependsOn H (box (r+1) : Set Site))
    (hexp : (∫ σ, Real.exp (H σ) ∂μ.toMeasure) ≤ 1) :
    (∫ σ, H σ ∂(approximation k r ht hg hz).toMeasure) ≤
      620 * |β| * ((box (r+1) \ box r).card : ℝ) := by
  let D := cubeStack k (r+1) ht hg hz
  let n := 2*(r+1)
  have hdep : DependsOn (⇑(D.density n)) (box (r+1) : Set Site) := by
    intro σ τ he
    apply D.density_congr
    intro i hi
    funext x
    exact he _ (row_site_mem k (r+1) ht hg hz hi x)
  obtain ⟨τ⟩ := nonempty_of_isProbabilityMeasure μ.toMeasure
  exact integral_le_surface r (D.density n) τ (D.density_pos n) hdep hg
    (D.law_window hdep τ) (D.integral_log_density le_rfl)
    (integral_energy_core_of_pairs k r ht hg hz _ fun _ hi => D.law_pair hi) H hc hd hexp

theorem tendsto_approximation (k : Fin 3) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hz : IsGibbsState 0 ρ)
    (hu : ∀ ν, IsTranslationInvariant ν → IsGibbsState β ν → ν = μ) :
    Tendsto (fun n => rooted n (approximation k (2*n) ht hg hz)) atTop (𝓝 μ) :=
  tendsto_rooted (u := fun n => approximation k (2*n) ht hg hz) hg
    (fun n => approximation_bound k (2*n) ht hg hz) hu

end QFTModel.ONModel3D.StatisticalMechanics.LayerChain
end
