module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.ProjectStage
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Normed.Module.Span
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Volume along a unit vector times volume on its perpendicular subspace.
Section volumes are measurable and uniformly bounded for compact bodies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K : Set E} {v : E} {b : ℝ} {f : E → ℝ}

namespace Chord

variable (c : Chord E)

abbrev Perp := ↥((ℝ ∙ c.axis)ᗮ)

def combine (p : ℝ × c.Perp) : E := p.1 • c.axis + p.2.val
def fiber (K : Set E) (t : ℝ) : Set c.Perp := {y | c.combine (t,y) ∈ K}
def width (K : Set E) (t : ℝ) : ℝ := volume.real (c.fiber K t)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem perpendicular (y : c.Perp) : ⟪c.axis,y.val⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.property

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
@[fun_prop] theorem continuous_combine : Continuous c.combine := by unfold combine; fun_prop

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem project_combine (t : ℝ) (y : c.Perp) : c.project (c.combine (t,y)) = c.along t := by
  simp [project,combine,inner_add_right,real_inner_smul_right,c.perpendicular,c.unit]

theorem combine_preserving :
    MeasurePreserving c.combine (volume.prod volume) volume := by
  let e : ℝ ≃ₗᵢ[ℝ] ↥(ℝ ∙ c.axis) := LinearIsometryEquiv.toSpanUnitSingleton _ c.unit
  exact (ℝ ∙ c.axis).orthogonalDecomposition.symm.measurePreserving.comp
    ((WithLp.volume_preserving_toLp _ _).comp
      (e.measurePreserving.prod (MeasurePreserving.id (volume : Measure c.Perp))))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fiber_closed (hk : IsClosed K) (t : ℝ) : IsClosed (c.fiber K t) :=
  hk.preimage (c.continuous_combine.comp (continuous_const.prodMk continuous_id))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem fiber_bound {R : ℝ} (hk : K ⊆ Metric.closedBall 0 R) (t : ℝ) :
    c.fiber K t ⊆ Metric.closedBall 0 R := by
  intro y hy
  have h : ‖c.combine (t,y)‖ ≤ R := by
    simpa [Metric.mem_closedBall] using hk (show c.combine (t,y) ∈ K from hy)
  rw [Metric.mem_closedBall,dist_zero_right]
  refine le_trans ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_) h
  rw [combine,norm_add_sq_real,real_inner_smul_left,c.perpendicular]
  change ‖y.val‖ ^ 2 ≤ _
  linarith [sq_nonneg ‖t • c.axis‖]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fiber_compact (hk : IsCompact K) (t : ℝ) : IsCompact (c.fiber K t) := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall 0
  exact (isCompact_closedBall _ _).of_isClosed_subset (c.fiber_closed hk.isClosed _)
    (c.fiber_bound hr t)

theorem width_measurable (hk : MeasurableSet K) : Measurable (c.width K) :=
  (measurable_measure_prodMk_left (ν := volume)
    (c.continuous_combine.measurable hk)).ennreal_toReal

theorem width_nonneg (K : Set E) (t : ℝ) : 0 ≤ c.width K t := measureReal_nonneg

theorem width_bounded (hk : IsCompact K) : ∃ C, ∀ t, c.width K t ≤ C := by
  obtain ⟨r,hr⟩ := hk.isBounded.subset_closedBall 0
  exact ⟨volume.real (Metric.closedBall (0 : c.Perp) r),
    fun t => measureReal_mono (c.fiber_bound hr t) measure_closedBall_lt_top.ne⟩

theorem integral_width (hk : IsCompact K) (hf : Continuous f) :
    (∫ x in K, f (c.project x)) = ∫ t, f (c.along t) * c.width K t := by
  let F := K.indicator (f ∘ c.project)
  have hi : Integrable F :=
    ((hf.comp c.continuous_project).continuousOn.integrableOn_compact hk).integrable_indicator
      hk.measurableSet
  have he : (∫ x, F x) = ∫ p, (F ∘ c.combine) p ∂volume.prod volume := by
    change _ = ∫ p, F (c.combine p) ∂volume.prod volume
    rw [← integral_map (μ := volume.prod volume) c.combine_preserving.measurable.aemeasurable
      (show AEStronglyMeasurable F _ by rw [c.combine_preserving.map_eq]; exact hi.1),
      c.combine_preserving.map_eq]
  rw [← integral_indicator hk.measurableSet]
  refine he.trans ?_
  rw [integral_prod _ (c.combine_preserving.integrable_comp_of_integrable hi)]
  apply integral_congr_ae
  filter_upwards with t
  have hfun : (fun y => (F ∘ c.combine) (t,y)) =
      (c.fiber K t).indicator (fun _ => f (c.along t)) := by
    funext y
    by_cases hy : c.combine (t,y) ∈ K
    · rw [indicator_of_mem (show y ∈ c.fiber K t from hy)]
      simp only [F,Function.comp_apply,indicator_of_mem hy,c.project_combine]
    · rw [indicator_of_notMem (show y ∉ c.fiber K t from hy)]
      exact indicator_of_notMem hy _
  rw [hfun,integral_indicator (c.fiber_closed hk.isClosed t).measurableSet,setIntegral_const,
    smul_eq_mul,mul_comm]
  rfl

end Chord

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Charge.Needle
end
