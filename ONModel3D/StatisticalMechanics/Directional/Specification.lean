module

public import ONModel3D.StatisticalMechanics.Directional.Update
public import ONModel3D.StatisticalMechanics.Directional.Mixture

/-! Posterior specification for a fixed infinite record. Conditioning on
any finite set of letters preserves the updated DLR equations for
each subregion of that set, ising-ii/random.md, lines 112–114. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open Filter
open scoped Topology

open MeasureTheory
open scoped InnerProductSpace

variable {N : ℕ+} {β : ℝ}

namespace Channel

variable (M : Channel N β) {U B S : Finset Site} {i j : Site} {b b' : Boundary N}
    {σ τ : SpinConfiguration N} {F : SpinConfiguration N → ℝ}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)}

def Resolves (B : Finset Site) (z : M.Record)
    (μ : ProbabilityMeasure (SpinConfiguration N)) : Prop :=
  ∀ F : C(SpinConfiguration N,ℝ), (∫ x, F x ∂μ.toMeasure) =
    ∫ x, M.update B z F x ∂μ.toMeasure

def IsPosterior (z : M.Record) (μ : ProbabilityMeasure (SpinConfiguration N)) :=
  ∀ B, M.Resolves B z μ

theorem closed_resolves (B : Finset Site) (z : M.Record) :
    IsClosed {μ | M.Resolves B z μ} := by
  simp only [Resolves, Set.ofPred_forall]
  exact isClosed_iInter fun F => isClosed_eq
    (ProbabilityMeasure.continuous_integral_continuousMap F)
    (ProbabilityMeasure.continuous_integral_continuousMap (M.update B z F))

theorem resample_subset (h : U ⊆ B) (z : M.Record) (σ : SpinConfiguration N)
    (G : C(SpinConfiguration N,ℝ)) :
    resample β U (M.observed B z G) σ =
      M.likelihood (B \ U) z σ * resample β U (M.observed U z G) σ := by
  have hl (η : Pattern N U) :
      M.likelihood B z (fillRegion U σ η) =
        M.likelihood (B \ U) z σ * M.likelihood U z (fillRegion U σ η) := by
    unfold likelihood
    rw [← Finset.prod_sdiff h]
    refine congrArg (· * _) (Finset.prod_congr rfl fun i hi => ?_)
    rw [fillRegion, dite_eq_right (Finset.mem_sdiff.mp hi).2]
  simp only [resample,finiteExpectation,observed_apply,hl,mul_assoc,integral_const_mul,mul_div_assoc]

theorem resample_update (U : Finset Site) (z : M.Record)
    (σ : SpinConfiguration N) (G : C(SpinConfiguration N,ℝ)) :
    resample β U (M.observed U z G) σ =
      resample β U (M.observed U z (M.update U z G)) σ := by
  rw [M.resample_eq, ← M.update_apply]
  simp only [resample,finiteExpectation,observed_apply,observation_apply,M.update_fill,
    mul_right_comm (M.likelihood _ _ _) (M.update U z G σ),integral_mul_const,div_mul_eq_mul_div]

theorem resolves_post (h : U ⊆ B) (z : M.Record)
    (hg : ∀ G : C(SpinConfiguration N,ℝ), (∫ σ, G σ ∂μ.toMeasure) =
      ∫ σ, resample β U G σ ∂μ.toMeasure) :
    M.Resolves U z (M.post B μ z).law := by
  intro F
  rw [M.post_eq,M.post_eq]
  refine congrArg (· / _) ?_
  change (∫ σ, M.observed B z F σ ∂μ.toMeasure) =
    ∫ σ, M.observed B z (M.update U z F) σ ∂μ.toMeasure
  rw [hg _,hg (M.observed B z (M.update U z F))]
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  rw [M.resample_subset h,M.resample_subset h,M.resample_update U z σ F]

theorem resolves_of_gibbs (h : U ⊆ B) (z : M.Record) (hg : IsGibbsState β μ) :
    M.Resolves U z (M.post B μ z).law := by
  refine M.resolves_post h z fun G => ?_
  rw [integral_update_of_gibbs hg U (G.continuous.integrable_of_hasCompactSupport
    (.of_compactSpace _))]
  simp only [integral_updateLaw]

theorem resolves_of_boundary (h : U ⊆ B) (z : M.Record) (σ : SpinConfiguration N) :
    M.Resolves U z (M.post B (updateLaw β B σ) z).law :=
  M.resolves_post h z (integral_resample_of_boundary β h (fun x => (σ x).val) σ
    (fun _ _ _ => rfl))

end Channel

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
