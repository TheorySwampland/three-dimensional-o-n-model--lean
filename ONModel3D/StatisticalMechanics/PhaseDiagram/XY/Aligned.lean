module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
public import ONModel3D.StatisticalMechanics.Reduction

/-! Aligned-boundary comparison on the lattice. Every limit of aligned
volumes dominates every finite character at all smaller nonnegative inverse
temperatures. Translation invariance of the competitor is unnecessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY

open scoped ComplexConjugate

variable {β γ : ℝ} {Λ S : Finset Site}
  {μ ν : ProbabilityMeasure (SpinConfiguration 2)}

def plusLaw (β : ℝ) (Λ : Finset Site) : ProbabilityMeasure (SpinConfiguration 2) :=
  updateLaw β Λ aligned

theorem charge_le_plus (hβ : 0 ≤ β) (hle : β ≤ γ) (hg : IsGibbsState β μ)
    (h : S ⊆ Λ) (p : Charge ↥S) (z : Circle) :
    readings μ (observe (chargeTest p z)) ≤
      readings (plusLaw γ Λ) (observe (chargeTest p 1)) := by
  rw [readings,readings,(isGibbsState_iff _ _).mp hg Λ S,plusLaw,integral_updateLaw]
  have he := integral_mono (μ := μ.toMeasure)
    ((continuous_resample β Λ (observe (chargeTest p z))).integrable_of_hasCompactSupport
      (.of_compactSpace _))
    (integrable_const (resample γ Λ (observe (chargeTest p 1)) aligned))
    (resample_charge_le hβ hle h p z)
  simpa using he

def DominatesCharges (γ : ℝ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : Prop :=
  ∀ β, 0 ≤ β → β ≤ γ → ∀ μ, IsGibbsState β μ → ∀ S : Finset Site,
    ∀ (p : Charge ↥S) (z : Circle), readings μ (observe (chargeTest p z)) ≤
      readings ν (observe (chargeTest p 1))

theorem dominatesCharges_of_cluster {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}
    (hΩ : ∀ S : Finset Site, ∀ᶠ i in l, S ⊆ Ω i)
    (hν : MapClusterPt ν l (fun i => plusLaw γ (Ω i))) :
    IsGibbsState γ ν ∧ DominatesCharges γ ν := by
  refine ⟨gibbs_of_volume_cluster (b := fun _ x => (aligned x).val)
    (σ := fun _ => aligned) tendsto_const_nhds hΩ hν,?_⟩
  intro β hβ hle μ hμ S p z
  have hc := ProbabilityMeasure.continuous_integral_continuousMap (observe (chargeTest p 1))
  exact (isClosed_le continuous_const hc).mem_of_mapClusterPt hν
    ((hΩ S).mono fun _ hs => charge_le_plus hβ hle hμ hs p z)

theorem exists_dominating (γ : ℝ) :
    ∃ ν : ProbabilityMeasure (SpinConfiguration 2), IsGibbsState γ ν ∧ DominatesCharges γ ν := by
  obtain ⟨ν,φ,hφ,hν⟩ := CompactSpace.tendsto_subseq (fun r => plusLaw γ (box r))
  exact ⟨ν,dominatesCharges_of_cluster eventually_subset_box
    (hν.mapClusterPt.of_comp hφ.tendsto_atTop)⟩

theorem charge_site_eq (x : Site) (μ : ProbabilityMeasure (SpinConfiguration 2)) :
    readings μ (observe (chargeTest (evaluation (⟨x,Finset.mem_singleton_self x⟩ :
      ↥({x} : Finset Site))) 1)) = readings (translate x μ) (directionTest axis.val) := by
  rw [readings,readings,integral_translate _ _ (directionTest axis.val).continuous]
  apply integral_congr_ae
  filter_upwards with σ
  change re (point (σ x) * 1) = ⟪axis.val,(σ (x+0)).val⟫_ℝ
  rw [add_zero,real_inner_comm,inner_eq,point_axis,div_one,mul_one]

theorem DominatesCharges.site (hd : DominatesCharges γ ν)
    (hβ : 0 ≤ β) (hle : β ≤ γ) (hg : IsGibbsState β μ) (x : Site) :
    readings (translate x μ) (directionTest axis.val) ≤
      readings (translate x ν) (directionTest axis.val) := by
  rw [← charge_site_eq,← charge_site_eq]
  exact hd β hβ hle μ hg _ _ _

theorem maximal_direction (β : ℝ) :
    ∃ μ : ProbabilityMeasure (SpinConfiguration 2),
      IsTranslationInvariant μ ∧ IsGibbsState β μ ∧
      readings μ (directionTest axis.val) = spontaneousMagnetization 2 β := by
  let v : MagnetizationSphere 2 β :=
    ⟨spontaneousMagnetization 2 β • axis.val, by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,norm_eq_of_mem_sphere,mul_one,
        Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc 2 β).1]⟩
  obtain ⟨μ,hμ,he⟩ := exists_ergodic_with_mean v
  refine ⟨μ,hμ.2.1,hμ.1,?_⟩
  rw [readings_directionTest,he]
  change ⟪axis.val,spontaneousMagnetization 2 β • axis.val⟫_ℝ = _
  rw [inner_smul_right,real_inner_self_eq_norm_sq,norm_eq_of_mem_sphere,one_pow,mul_one]

theorem maximal_length_mono (hβ : 0 ≤ β) (hle : β ≤ γ) :
    spontaneousMagnetization 2 β ≤ spontaneousMagnetization 2 γ := by
  obtain ⟨ν,hν,hd⟩ := exists_dominating γ
  obtain ⟨μ,ht,hg,he⟩ := maximal_direction β
  have hb (x : Site) : spontaneousMagnetization 2 β ≤
      readings (translate x ν) (directionTest axis.val) := by
    rw [← he]
    exact (show readings μ (directionTest axis.val) =
      readings (translate x μ) (directionTest axis.val) by rw [(translationInvariant_iff _).mp ht x]).trans_le
        (hd.site hβ hle hg x)
  obtain ⟨ρ,hs,hr,hm⟩ := exists_translationInvariant_gibbs_of_lower_bound hν _ hb
  change spontaneousMagnetization 2 β ≤ readings ρ (directionTest axis.val) at hm
  rw [readings_directionTest] at hm
  refine hm.trans ((real_inner_le_norm _ _).trans ?_)
  rw [norm_eq_of_mem_sphere,one_mul]
  exact norm_magnetization_le hs hr

end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
