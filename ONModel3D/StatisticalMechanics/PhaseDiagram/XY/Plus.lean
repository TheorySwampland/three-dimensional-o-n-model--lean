module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Determination

/-! The aligned law is a pure, translation-invariant Gibbs state. The
entire family of exhausting aligned volumes converges to it. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {S : Finset Site}

theorem DominatesCharges.unique (hd : DominatesCharges β ν) (hβ : 0 ≤ β)
    (hg : IsGibbsState β ν) (hμ : IsGibbsState β μ) (hm : DominatesCharges β μ) : μ = ν :=
  hd.ext hβ hg hμ fun S p =>
    le_antisymm (hd β hβ le_rfl μ hμ S p 1) (hm β hβ le_rfl ν hg S p 1)

def moveCharge (a : Site) (p : Charge ↥S) : Charge ↥(move a S) :=
  p.comp
    { toFun := fun y i => y (moveIndex a S i)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      continuous_toFun := continuous_pi fun i => continuous_apply (moveIndex a S i) }

theorem readings_moveCharge (a : Site) (μ : ProbabilityMeasure (SpinConfiguration 2))
    (p : Charge ↥S) (z : Circle) :
    readings μ (observe (chargeTest (moveCharge a p) z)) =
      readings (translate a μ) (observe (chargeTest p z)) := by
  rw [readings,readings,integral_translate _ _ (observe (chargeTest p z)).continuous]
  rfl

theorem DominatesCharges.translate (hd : DominatesCharges β ν) (a : Site) :
    DominatesCharges β (StatisticalMechanics.translate a ν) := by
  intro γ hγ hle μ hg S p z
  have h := hd γ hγ hle (StatisticalMechanics.translate (-a) μ)
    (gibbs_translate hg (-a)) _ (moveCharge a p) z
  rwa [readings_moveCharge,readings_moveCharge,translate_add,neg_add_cancel,translate_zero] at h

theorem DominatesCharges.stationary (hd : DominatesCharges β ν) (hβ : 0 ≤ β)
    (hg : IsGibbsState β ν) : IsTranslationInvariant ν :=
  (translationInvariant_iff _).mpr fun a =>
    hd.unique hβ hg (gibbs_translate hg a) (hd.translate a)

theorem DominatesCharges.pure (hd : DominatesCharges β ν) (hβ : 0 ≤ β)
    (hg : IsGibbsState β ν) : IsPureGibbsState β ν := by
  refine ⟨⟨ν,hg,rfl⟩,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩ _ ⟨ρ,hρ,rfl⟩ hseg
  apply congrArg ProbabilityMeasure.toMeasure
  apply hd.ext hβ hg hμ
  intro S p
  obtain ⟨a,b,ha,hb,hs,he⟩ := readings_openSegment hseg
  have hx := congrFun he (observe (chargeTest p 1))
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hx
  refine (hd β hβ le_rfl μ hμ S p 1).antisymm (le_of_not_gt fun hlt => ?_)
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hlt ha)
    (mul_le_mul_of_nonneg_left (hd β hβ le_rfl ρ hρ S p 1) hb.le)
  rw [hx,← add_mul,hs,one_mul] at h
  exact lt_irrefl _ h

theorem DominatesCharges.mean (hd : DominatesCharges β ν) (hβ : 0 ≤ β)
    (hg : IsGibbsState β ν) :
    magnetization ν = spontaneousMagnetization 2 β • axis.val := by
  obtain ⟨μ,_,hμ,he⟩ := maximal_direction β
  have h := hd.site hβ le_rfl hμ 0
  rw [translate_zero,translate_zero,he,readings_directionTest] at h
  have hu := norm_magnetization_le (hd.stationary hβ hg) hg
  have hm := (spontaneousMagnetization_mem_Icc 2 β).1
  apply Eq.symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  apply le_antisymm _ (sq_nonneg _)
  rw [norm_sub_sq_real,norm_smul,norm_eq_of_mem_sphere,Real.norm_of_nonneg hm,
    mul_one,real_inner_smul_left]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hu 2,mul_le_mul_of_nonneg_left h hm]

def plusState (β : ℝ) : ProbabilityMeasure (SpinConfiguration 2) :=
  (exists_dominating β).choose

theorem plus_gibbs (β : ℝ) : IsGibbsState β (plusState β) :=
  (exists_dominating β).choose_spec.1

theorem plus_dominates (β : ℝ) : DominatesCharges β (plusState β) :=
  (exists_dominating β).choose_spec.2

theorem tendsto_plusLaw (hβ : 0 ≤ β) {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i) :
    Tendsto (fun i => plusLaw β (Ω i)) l (𝓝 (plusState β)) := by
  apply tendsto_nhds_of_unique_mapClusterPt
  intro μ hμ
  obtain ⟨hg,hd⟩ := dominatesCharges_of_cluster hΩ hμ
  exact (plus_dominates β).unique hβ (plus_gibbs β) hg hd

theorem plus_stationary (hβ : 0 ≤ β) : IsTranslationInvariant (plusState β) :=
  (plus_dominates β).stationary hβ (plus_gibbs β)

theorem plus_pure (hβ : 0 ≤ β) : IsPureGibbsState β (plusState β) :=
  (plus_dominates β).pure hβ (plus_gibbs β)

theorem plus_ergodic (hβ : 0 ≤ β) : IsErgodicGibbsState β (plusState β) :=
  ergodic_of_pure (plus_stationary hβ) (plus_pure hβ)

theorem plus_mean (hβ : 0 ≤ β) :
    magnetization (plusState β) = spontaneousMagnetization 2 β • axis.val :=
  (plus_dominates β).mean hβ (plus_gibbs β)

theorem plus_length (hβ : 0 ≤ β) :
    ‖magnetization (plusState β)‖ = spontaneousMagnetization 2 β := by
  rw [plus_mean hβ,norm_smul,norm_eq_of_mem_sphere,mul_one,
    Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc 2 β).1]

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
