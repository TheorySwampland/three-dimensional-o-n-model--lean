module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Face.Unique
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Endpoint
public import ONModel3D.StatisticalMechanics.PhaseDiagram.PlanarDiagram
public import ONModel3D.StatisticalMechanics.PhaseDiagram.ZeroMagnetization

/-! Every vector of maximal length labels a unique stationary
Gibbs state. This gives a continuous family of pure states before
any statement that the family exhausts the ergodic states. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

private theorem maximal_phase_three (hN : 3 ≤ N.val) (hβ : 0 < β)
    (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hm : ‖magnetization μ‖ = spontaneousMagnetization N β) :
    IsPureGibbsState β μ ∧ ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant ν → IsGibbsState β ν → magnetization ν = magnetization μ → ν = μ := by
  let e : Fin N := ⟨0,N.property⟩
  let w : SpinSpace N := spontaneousMagnetization N β • EuclideanSpace.single e 1
  have hw : ‖magnetization μ‖ = ‖w‖ := by
    simp [w,norm_smul,EuclideanSpace.single,PiLp.norm_single,hm,
      Real.norm_of_nonneg (spontaneousMagnetization_mem_Icc N β).1]
  let U := (ℝ ∙ (magnetization μ - w))ᗮ.reflection
  have hu : U (magnetization μ) = w := Submodule.reflection_sub hw
  have ha : Face.IsMaximal β e (rotateLaw U μ) :=
    .of_mean (stationary_rotate U ht) (gibbs_rotate U hg)
      ((magnetization_rotate U μ).trans hu)
  constructor
  · simpa only [rotateLaw_symm] using pure_rotate U.symm (ha.pure hN hβ)
  · intro ν ht' hg' he
    have hb : Face.IsMaximal β e (rotateLaw U ν) :=
      .of_mean (stationary_rotate U ht') (gibbs_rotate U hg') (by
        rw [magnetization_rotate,he,hu])
    exact rotateLaw_injective U (hb.unique hN hβ ha)

theorem maximal_phase (hβ : 0 < β) (ht : IsTranslationInvariant μ) (hg : IsGibbsState β μ)
    (hm : ‖magnetization μ‖ = spontaneousMagnetization N β) :
    IsPureGibbsState β μ ∧ ∀ ν : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant ν → IsGibbsState β ν → magnetization ν = magnetization μ → ν = μ := by
  let v : MagnetizationSphere N β :=
    ⟨magnetization μ,by rw [Metric.mem_sphere,dist_zero_right,hm]⟩
  by_cases h₁ : N.val = 1
  · have he : N = 1 := PNat.eq h₁
    subst N
    refine ⟨pure_of_maximal_one hβ.le ht hg hm,fun ν ht' hg' hν => ?_⟩
    exact (unique_stationary_at_endpoint hβ.le v).unique ⟨ht',hg',hν⟩ ⟨ht,hg,rfl⟩
  by_cases h₂ : N.val = 2
  · have he : N = 2 := PNat.eq h₂
    subst N
    have hc := (phase_diagram_two.2.2 β hβ).2.2
    obtain ⟨_,hu,hp⟩ := (classification_iff 2 β).mp hc
    have heμ := (ergodic_iff_maximal_of_classification hc ht hg).mpr hm
    refine ⟨hp _ heμ,fun ν ht' hg' hν => ?_⟩
    exact hu _ _ ((ergodic_iff_maximal_of_classification hc ht' hg').mpr (by rwa [hν]))
      heμ hν
  have hn : 1 ≤ N.val := N.property
  exact maximal_phase_three (by omega) hβ ht hg hm

theorem unique_stationary_at_maximum (hβ : 0 < β) (v : MagnetizationSphere N β) :
    ∃! μ : ProbabilityMeasure (SpinConfiguration N),
      IsTranslationInvariant μ ∧ IsGibbsState β μ ∧ magnetization μ = v.val := by
  obtain ⟨μ,hμ,he⟩ := exists_ergodic_with_mean v
  refine ⟨μ,⟨hμ.2.1,hμ.1,he⟩,?_⟩
  rintro ν ⟨ht,hg,hm⟩
  exact (maximal_phase hβ hμ.2.1 hμ.1 (by rw [he,norm_sphere])).2 _ ht hg (hm.trans he.symm)

theorem stabilizer_of_maximal (hβ : 0 < β) (ht : IsTranslationInvariant μ)
    (hg : IsGibbsState β μ) (hm : ‖magnetization μ‖ = spontaneousMagnetization N β) :
    StabilizerInvariant μ := by
  intro U hU
  exact (maximal_phase hβ ht hg hm).2 _ (stationary_rotate U ht) (gibbs_rotate U hg)
    ((magnetization_rotate U μ).trans hU)

def maximalPhase (hβ : 0 < β) (v : MagnetizationSphere N β) :
    ProbabilityMeasure (SpinConfiguration N) :=
  (unique_stationary_at_maximum hβ v).exists.choose

theorem maximalPhase_spec (hβ : 0 < β) (v : MagnetizationSphere N β) :
    IsTranslationInvariant (maximalPhase hβ v) ∧ IsGibbsState β (maximalPhase hβ v) ∧
    magnetization (maximalPhase hβ v) = v.val :=
  (unique_stationary_at_maximum hβ v).exists.choose_spec

theorem maximalPhase_pure (hβ : 0 < β) (v : MagnetizationSphere N β) :
    IsPureGibbsState β (maximalPhase hβ v) := by
  obtain ⟨ht,hg,hm⟩ := maximalPhase_spec hβ v
  exact (maximal_phase hβ ht hg (by rw [hm,norm_sphere])).1

theorem continuous_maximalPhase (N : ℕ+) (hβ : 0 < β) :
    Continuous (maximalPhase (N := N) hβ) :=
  continuous_phase_of_unique (maximalPhase_spec hβ)
    fun v _ hx _ hy => (unique_stationary_at_maximum hβ v).unique hx hy

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
