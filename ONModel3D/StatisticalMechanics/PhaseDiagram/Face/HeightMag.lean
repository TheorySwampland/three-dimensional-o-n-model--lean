module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.HeightLimit
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement.Magnetization
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Removing the height weight in a dominated Gibbs state. As in
Critical.Replacement.Magnetization, a Gibbs marginal gives zero mass to
the transverse equator, and the single-site sign is bounded by one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory Sign
open scoped Topology
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement
  (limitLaw plus plusMag plus_height_single gibbs_height_ne continuous_plusMag abs_plusMag)

variable {N : ℕ+} {β : ℝ} {e : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}

theorem Dominated.ae_height_zero (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) (S : Finset Site) :
    ∀ᵐ σ ∂ν.toMeasure, (∫ τ, observe (heightSum u S) τ ∂(limitLaw u β σ).toMeasure) = 0 := by
  obtain ⟨μ,hm,hd⟩ := hν.2
  exact hm.ae_height_zero hβ u hu hd S

theorem Dominated.tendsto_height (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) (S : Finset Site) :
    ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => plus u β Λ (observe (heightSum u S)) σ) atTop (𝓝 0) := by
  obtain ⟨μ,hm,hd⟩ := hν.2
  exact hm.tendsto_height hβ u hu hd S

theorem Dominated.ae_plusMag (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) (x : Site) :
    ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => plusMag u β Λ σ x) atTop (𝓝 0) := by
  filter_upwards [hν.tendsto_height hβ u hu {x},gibbs_height_ne hν.1 u x] with σ hs hx
  have ht := hs.div_const |height u (σ x)|
  simpa only [plus_height_single,zero_div,mul_div_cancel_left₀ _ (abs_ne_zero.mpr hx)] using ht

theorem Dominated.tendsto_plusMag (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) (x : Site) :
    Tendsto (fun Λ => ∫ σ, plusMag u β Λ σ x ∂ν.toMeasure) atTop (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := ν.toMeasure)
    (F := fun Λ σ => plusMag u β Λ σ x) (f := fun _ => (0 : ℝ)) (fun _ => (1 : ℝ))
    (Eventually.of_forall fun Λ => (continuous_plusMag u β Λ x).aestronglyMeasurable)
    (Eventually.of_forall fun Λ => ae_of_all _ fun σ => by
      rw [Real.norm_eq_abs]
      exact abs_plusMag u β Λ σ x)
    (integrable_const _) (hν.ae_plusMag hβ u hu x)
  simpa only [integral_zero] using ht

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
