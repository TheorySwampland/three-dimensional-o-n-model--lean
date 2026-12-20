module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.PureMixture
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Orthogonal
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Topology.Algebra.Star.Unitary
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Group.Integral

/-! Averaging by the full internal orthogonal group. For a pure barycenter
the average determines the original Gibbs law pointwise, including at the
identity element of the group. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

open TopologicalSpace

variable {N : ℕ+} {β : ℝ} {μ ν : ProbabilityMeasure (SpinConfiguration N)}

/-- The orthogonal group as the unitary elements of the real operator algebra. -/
abbrev SpinGroup (N : ℕ+) := ↥(unitary (SpinSpace N →L[ℝ] SpinSpace N))

scoped instance spinOpStar (N : ℕ+) : ContinuousStar (SpinSpace N →L[ℝ] SpinSpace N) :=
  ⟨ContinuousLinearMap.adjoint.continuous⟩

scoped instance spinGroupCompact (N : ℕ+) : CompactSpace (SpinGroup N) := by
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : SpinSpace N →L[ℝ] SpinSpace N) 1).of_isClosed_subset
    isClosed_unitary ?_
  intro g hg
  rw [Metric.mem_closedBall, dist_zero_right]
  apply g.opNorm_le_bound zero_le_one
  intro x
  rw [one_mul]
  exact (Unitary.norm_map (⟨g,hg⟩ : SpinGroup N) x).le

def uniformGroup (N : ℕ+) : ProbabilityMeasure (SpinGroup N) :=
  ⟨Measure.haarMeasure ⊤, ⟨by
    simpa only [PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : PositiveCompacts (SpinGroup N))))⟩⟩

instance (N : ℕ+) : (uniformGroup N).toMeasure.IsHaarMeasure :=
  Measure.isHaarMeasure_haarMeasure (⊤ : PositiveCompacts (SpinGroup N))

/-- Use the inverse in the action so that only left invariance of Haar
measure is needed to prove invariance of the averaged test. -/
def spinAction (g : SpinGroup N) : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N :=
  Unitary.linearIsometryEquiv g⁻¹

theorem continuous_spinAction (N : ℕ+) :
    Continuous fun p : SpinGroup N × Spin N => rotatePoint (spinAction p.1) p.2 := by
  have hi : Continuous fun p : SpinGroup N × Spin N => p.1⁻¹ :=
    continuous_inv.comp continuous_fst
  have hu : Continuous fun p : SpinGroup N × Spin N => (p.1⁻¹).val :=
    continuous_subtypeVal.comp hi
  have h : Continuous fun p : SpinGroup N × Spin N => (p.1⁻¹).val p.2.val :=
    hu.clm_apply (continuous_subtypeVal.comp continuous_snd)
  exact h.subtype_mk fun p => (rotatePoint (spinAction p.1) p.2).property

theorem continuous_group_pattern (N : ℕ+) (S : Finset Site) :
    Continuous fun p : SpinGroup N × Pattern N S => rotatePattern (spinAction p.1) S p.2 :=
  continuous_pi fun i => (continuous_spinAction N).comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

theorem continuous_group_config (N : ℕ+) :
    Continuous fun p : SpinGroup N × SpinConfiguration N => rotateConfig (spinAction p.1) p.2 :=
  continuous_pi fun i => (continuous_spinAction N).comp
    (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))

theorem continuous_group_law (μ : ProbabilityMeasure (SpinConfiguration N)) :
    Continuous fun g : SpinGroup N => rotateLaw (spinAction g) μ := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro F
  simp only [rotateLaw, ProbabilityMeasure.toMeasure_map, integral_map
    (rotateConfig _).measurable.aemeasurable F.continuous.aestronglyMeasurable]
  let f := fun g : SpinGroup N => fun σ => F (rotateConfig (spinAction g) σ)
  have hf : Continuous f.uncurry := F.continuous.comp (continuous_group_config N)
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (μ := μ.toMeasure) hf isCompact_univ
def orthogonalAverage (μ : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) :=
  mixture _ (measurable_event_of_continuous (continuous_group_law μ)) (uniformGroup N)

theorem gibbs_orthogonalAverage (hμ : IsGibbsState β μ) :
    IsGibbsState β (orthogonalAverage μ) :=
  gibbs_mixture _ _ fun g => gibbs_rotate (spinAction g) hμ

theorem rotateLaw_identity (μ : ProbabilityMeasure (SpinConfiguration N)) :
    rotateLaw (spinAction 1) μ = μ := by
  have he : rotateConfig (spinAction (1 : SpinGroup N)) = Homeomorph.refl _ := by
    apply Homeomorph.ext
    intro σ
    funext x
    apply Subtype.ext
    change spinAction 1 (σ x).val = (σ x).val
    simp [spinAction]
  apply ProbabilityMeasure.toMeasure_injective
  simp [rotateLaw,he]

/-- No invariance assumption on the input is necessary. -/
theorem eq_of_pure_average (hμ : IsGibbsState β μ) (hp : IsPureGibbsState β ν)
    (he : orthogonalAverage μ = ν) : μ = ν := by
  subst ν
  exact (rotateLaw_identity μ).symm.trans (eq_of_pure_mixture (π := uniformGroup N)
    (continuous_group_law μ) (fun g => gibbs_rotate (spinAction g) hμ) hp 1)

variable {S : Finset Site}

def averageTest (F : C(Pattern N S,ℝ)) : C(Pattern N S,ℝ) :=
  ⟨fun η => ∫ g, F (rotatePattern (spinAction g) S η) ∂(uniformGroup N).toMeasure,by
    let f := fun η => fun g : SpinGroup N => F (rotatePattern (spinAction g) S η)
    have hf : Continuous f.uncurry :=
      F.continuous.comp ((continuous_group_pattern N S).comp continuous_swap)
    simpa only [Measure.restrict_univ] using continuous_parametric_integral_of_continuous
      (μ := (uniformGroup N).toMeasure) hf isCompact_univ⟩

theorem averageTest_rotate (F : C(Pattern N S,ℝ))
    (U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N) (η : Pattern N S) :
    averageTest F (rotatePattern U S η) = averageTest F η := by
  let h : SpinGroup N := (Unitary.linearIsometryEquiv.symm U)⁻¹
  have he (g : SpinGroup N) :
      rotatePattern (spinAction (h*g)) S η =
        rotatePattern (spinAction g) S (rotatePattern U S η) := by
    funext i
    apply Subtype.ext
    change spinAction (h*g) (η i).val = spinAction g (U (η i).val)
    rw [spinAction, mul_inv_rev, map_mul,
      show Unitary.linearIsometryEquiv h⁻¹ = U by simp [h]]
    rfl
  have hi := integral_mul_left_eq_self (μ := (uniformGroup N).toMeasure)
    (fun g => F (rotatePattern (spinAction g) S η)) h
  simp only [he] at hi
  exact hi

theorem integral_averageTest (μ : ProbabilityMeasure (SpinConfiguration N))
    (F : C(Pattern N S,ℝ)) :
    (∫ σ, observe (averageTest F) σ ∂μ.toMeasure) =
      ∫ σ, observe F σ ∂(orthogonalAverage μ).toMeasure := by
  let f := fun g : SpinGroup N => fun σ => observe F (rotateConfig (spinAction g) σ)
  have hf : Continuous f.uncurry := (observe F).continuous.comp (continuous_group_config N)
  rw [orthogonalAverage,integral_mixture _ _ (observe F).continuous]
  simp only [rotateLaw,ProbabilityMeasure.toMeasure_map,integral_map
    (rotateConfig _).measurable.aemeasurable (observe F).continuous.aestronglyMeasurable]
  exact (integral_integral_swap (μ := (uniformGroup N).toMeasure) (ν := μ.toMeasure)
    (hf.integrable_of_hasCompactSupport (.of_compactSpace _))).symm

theorem orthogonalAverage_eq_self
    (hν : ∀ U : SpinSpace N ≃ₗᵢ[ℝ] SpinSpace N, rotateLaw U ν = ν) :
    orthogonalAverage ν = ν := by
  apply ext_of_observe
  intro S F
  rw [orthogonalAverage,integral_mixture _ _ (observe F).continuous]
  simp [hν]


end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
