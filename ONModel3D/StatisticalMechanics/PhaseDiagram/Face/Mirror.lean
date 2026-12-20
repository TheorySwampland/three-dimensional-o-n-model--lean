module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.HeightLimit
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Transverse sign recovery on a supporting face, as in
continuity/resample.md, lines 49–57. The argument of
Critical.Replacement.Recovery applies along a chosen transverse
direction using the vanishing height on this face. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face

open Filter MeasureTheory Sign
open scoped Topology InnerProductSpace NNReal
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Replacement

variable {N : ℕ+} {β : ℝ} {e : Fin N} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

theorem IsMaximal.rotate (hm : IsMaximal β e μ) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : U (EuclideanSpace.single e 1) = EuclideanSpace.single e 1) :
    IsMaximal β e (rotateLaw U μ) := by
  apply IsMaximal.of_mean (stationary_rotate U hm.stationary) (gibbs_rotate U hm.gibbs)
  rw [magnetization_rotate,hm.mean,map_smul,hU]

theorem Dominated.rotate (hν : Dominated β e ν) (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N)
    (hU : U (EuclideanSpace.single e 1) = EuclideanSpace.single e 1) :
    Dominated β e (rotateLaw U ν) := by
  obtain ⟨hg,μ,hm,hd⟩ := hν
  exact ⟨gibbs_rotate U hg,rotateLaw U μ,hm.rotate U hU,hd.map (rotateConfig U).measurable⟩

theorem Dominated.tendsto_update (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) {S : Finset Site}
    {F : C(Pattern N S,ℝ)} {L : ℝ≥0} (hf : LipschitzWith L F) :
    ∀ᵐ σ ∂ν.toMeasure, Tendsto (fun Λ => update u β Λ (observe F) σ) atTop
      (𝓝 (∫ τ, observe F τ ∂(limitLaw u β σ).toMeasure)) := by
  obtain ⟨_,μ,hm,hd⟩ := hν
  filter_upwards [hm.tendsto_height hβ u hu hd S] with σ hσ
  have hx := hσ.const_mul (2 * (L:ℝ))
  rw [mul_zero] at hx
  have hr : Tendsto (fun Λ => update u β Λ (observe F) σ - plus u β Λ (observe F) σ)
      atTop (𝓝 0) := squeeze_zero_norm (fun Λ => by
        rw [Real.norm_eq_abs]; exact update_bound u hβ Λ hf σ) hx
  simpa only [sub_add_cancel,zero_add] using
    hr.add (tendsto_plus u hβ σ (observe F).continuous)

theorem Dominated.recover (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) : replacement u hβ ν = ν := by
  apply Sign.ext_of_lipschitz
  intro S F L hf
  let G := observe F
  have hi := tendsto_integral_filter_of_dominated_convergence (μ := ν.toMeasure)
    (F := fun Λ => update u β Λ G)
    (f := fun σ => ∫ τ, G τ ∂(limitLaw u β σ).toMeasure) (fun _ => ‖G‖)
    (Eventually.of_forall fun Λ => (continuous_update u β Λ G.continuous).aestronglyMeasurable)
    (Eventually.of_forall fun Λ => Eventually.of_forall fun σ => by
      rw [Real.norm_eq_abs]; exact abs_update_le u β Λ σ G)
    (integrable_const _) (hν.tendsto_update hβ u hu hf)
  rw [readings,integral_replacement u hβ ν (observe F).continuous]
  exact tendsto_nhds_unique hi (tendsto_const_nhds.congr'
    (Eventually.of_forall fun Λ => (integral_update hν.1 u Λ G.continuous).symm))

theorem Dominated.integral (hν : Dominated β e ν) (hβ : 0 ≤ β)
    (u : Spin N) (hu : u.val e = 0) {F : SpinConfiguration N → ℝ} (hc : Continuous F) :
    (∫ σ, F σ ∂ν.toMeasure) = ∫ σ, ∫ τ, F τ ∂(limitLaw u β σ).toMeasure ∂ν.toMeasure := by
  rw [← integral_replacement u hβ ν hc,hν.recover hβ u hu]

private theorem replacement_positive_law (hβ : 0 ≤ β) (u : Spin N)
    (μ : ProbabilityMeasure (SpinConfiguration N)) :
    replacement u hβ (μ.map (positive u)) = replacement u hβ μ := by
  apply ProbabilityMeasure.toMeasure_injective
  ext E hE
  rw [replacement,replacement,mixture_apply _ _ hE,mixture_apply _ _ hE,
    ProbabilityMeasure.toMeasure_map,lintegral_map (measurable_event u hβ E hE)
      (continuous_positive u).measurable]
  simp only [limitLaw_positive]

theorem equal_of_positive (hβ : 0 < β) (u : Spin N) (hu : u.val e = 0)
    (hμ : Dominated β e μ) (hν : Dominated β e ν)
    (he : μ.map (positive u) = ν.map (positive u)) : μ = ν := by
  rw [← hμ.recover hβ.le u hu,← hν.recover hβ.le u hu,
    ← replacement_positive_law hβ.le u μ,he,replacement_positive_law]

theorem mirror_axis (u : Spin N) (hu : u.val e = 0) :
    Sign.mirror u (EuclideanSpace.single e 1) = EuclideanSpace.single e 1 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right,EuclideanSpace.inner_single_right]
  simp [hu]

theorem Dominated.reflection (hν : Dominated β e ν) (hβ : 0 < β)
    (u : Spin N) (hu : u.val e = 0) : rotateLaw (Sign.mirror u) ν = ν := by
  apply equal_of_positive hβ u hu (hν.rotate _ (mirror_axis u hu)) hν
  apply ProbabilityMeasure.toMeasure_injective
  simp only [rotateLaw,ProbabilityMeasure.toMeasure_map]
  rw [Measure.map_map (continuous_positive u).measurable (rotateConfig _).measurable]
  exact congrArg (fun f => ν.toMeasure.map f) (funext (positive_mirror u))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Face
end
