module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.RedJoint
public import Mathlib.Dynamics.Ergodic.Ergodic
import MaximalCorrelation.Mixing
import Mathlib.MeasureTheory.Measure.MeasuredSets

/-! Cylinder approximation upgrades the mixing of red count windows to
mixing on the full product sigma-algebra. Each nonzero translation is
ergodic for the marginal red law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace XY
namespace Current

open scoped symmDiff ENNReal

variable {β : ℝ} {s t u v : Set Counts}

private theorem red_cylinder_mixing (hβ : 0 ≤ β)
    (hs : s ∈ measurableCylinders (fun _ : LatticeArrow => ℕ))
    (ht : t ∈ measurableCylinders (fun _ : LatticeArrow => ℕ)) :
    Tendsto (fun a => (limitLaw .red hβ).toMeasure.real (s ∩ (shiftCounts a ⁻¹' t)))
      cofinite (𝓝 ((limitLaw .red hβ).toMeasure.real s * (limitLaw .red hβ).toMeasure.real t)) := by
  obtain ⟨I,U,_,rfl⟩ := (mem_measurableCylinders _).mp hs
  obtain ⟨J,V,_,rfl⟩ := (mem_measurableCylinders _).mp ht
  exact red_window_mixing hβ (arrows I) (arrows J) U V

theorem exists_count_window (μ : Measure Counts) [IsFiniteMeasure μ] (hs : MeasurableSet s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ measurableCylinders (fun _ : LatticeArrow => ℕ), μ.real (u ∆ s) < ε := by
  let C := measurableCylinders (fun _ : LatticeArrow => ℕ)
  have hu : Set.univ ∈ C := univ_mem_measurableCylinders _
  have hcover : ∃ D : Set (Set Counts), D.Countable ∧ D ⊆ C ∧ μ (⋃₀ D)ᶜ = 0 :=
    ⟨{Set.univ},Set.countable_singleton _,Set.singleton_subset_iff.mpr hu,by simp⟩
  obtain ⟨u,hc,h⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    isSetRing_measurableCylinders hcover generateFrom_measurableCylinders.symm hs
      (ENNReal.ofReal_pos.mpr hε)
  exact ⟨u,hc,ENNReal.toReal_lt_of_lt_ofReal h⟩

private theorem change_first (μ : Measure Counts) [IsProbabilityMeasure μ]
    (hs : MeasurableSet s) (hu : MeasurableSet u) (ht : MeasurableSet t) :
    |μ.real (u ∩ t) - μ.real (s ∩ t)| ≤ μ.real (u ∆ s) ∧
      |μ.real u * μ.real t - μ.real s * μ.real t| ≤ μ.real (u ∆ s) := by
  constructor
  · refine (abs_measureReal_sub_le_measureReal_symmDiff (hu.inter ht).nullMeasurableSet
      (hs.inter ht).nullMeasurableSet).trans ?_
    rw [← Set.inter_symmDiff_distrib_right]
    exact measureReal_mono Set.inter_subset_left
  · rw [← sub_mul,abs_mul,abs_of_nonneg measureReal_nonneg]
    exact (mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one).trans
      (abs_measureReal_sub_le_measureReal_symmDiff hu.nullMeasurableSet hs.nullMeasurableSet)

private theorem change_second (μ : Measure Counts) [IsProbabilityMeasure μ]
    (hs : MeasurableSet s) (ht : MeasurableSet t) (hv : MeasurableSet v)
    {f : Counts → Counts} (hf : MeasurePreserving f μ μ) :
    |μ.real (s ∩ (f ⁻¹' v)) - μ.real (s ∩ (f ⁻¹' t))| ≤ μ.real (v ∆ t) ∧
      |μ.real s * μ.real v - μ.real s * μ.real t| ≤ μ.real (v ∆ t) := by
  constructor
  · have h := (change_first μ (hf.measurable ht) (hf.measurable hv) hs).1
    rwa [Set.inter_comm _ s,Set.inter_comm _ s,← Set.preimage_symmDiff,
      hf.measureReal_preimage (hv.symmDiff ht).nullMeasurableSet] at h
  · rw [mul_comm (μ.real s),mul_comm (μ.real s)]
    exact (change_first μ ht hv hs).2

theorem red_mixing (hβ : 0 ≤ β) (hs : MeasurableSet s) (ht : MeasurableSet t) :
    Tendsto (fun a => (limitLaw .red hβ).toMeasure.real (s ∩ (shiftCounts a ⁻¹' t)))
      cofinite (𝓝 ((limitLaw .red hβ).toMeasure.real s * (limitLaw .red hβ).toMeasure.real t)) := by
  let μ := (limitLaw .red hβ).toMeasure
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hq : 0 < ε/5 := by positivity
  obtain ⟨u,hU,h₁⟩ := exists_count_window μ hs hq
  obtain ⟨v,hV,h₂⟩ := exists_count_window μ ht hq
  have hu := MeasurableSet.of_mem_measurableCylinders hU
  have hv := MeasurableSet.of_mem_measurableCylinders hV
  filter_upwards [Metric.tendsto_nhds.mp (red_cylinder_mixing hβ hU hV) _ hq] with a ha
  have hf := limitLaw_stationary .red hβ a
  have hp := (change_first μ hs hu (hf.measurable ht)).1
  have hw := (change_first μ hs hu ht).2
  obtain ⟨hr,hz⟩ := change_second μ hu ht hv hf
  rw [Real.dist_eq,abs_lt] at ha ⊢
  rw [abs_le] at hp hw hr hz
  constructor <;> linarith only [h₁,h₂,hp.1,hp.2,hw.1,hw.2,hr.1,hr.2,hz.1,hz.2,ha.1,ha.2]

theorem red_ergodic (hβ : 0 ≤ β) {a : Site} (ha : a ≠ 0) :
    Ergodic (shiftCounts a) (limitLaw .red hβ).toMeasure := by
  refine Ergodic.of_preimage_eq (limitLaw_stationary .red hβ a) ?_
  intro s hs he
  let μ := (limitLaw .red hβ).toMeasure
  have hi (n : ℕ) : shiftCounts (n • a) ⁻¹' s = s := by
    induction n with
    | zero =>
      simp only [zero_smul,funext shiftCounts_zero]
      rfl
    | succ n ih =>
      have h : shiftCounts ((n+1) • a) = shiftCounts a ∘ shiftCounts (n • a) := by
        funext m
        rw [succ_nsmul,Function.comp_apply,shiftCounts_add]
      rw [h,Set.preimage_comp,he,ih]
  have ht := (red_mixing hβ hs hs).comp
    (QFTInfra.LatticeMaximalCorrelation.tendsto_nsmul_cofinite ha)
  have hl : μ.real s * μ.real s = μ.real s := by
    exact tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds
      (Eventually.of_forall fun n => by simp only [Function.comp_apply,hi,Set.inter_self]; rfl)
  rw [eventuallyEmptyOrUniv_iff]
  have hp : μ.real s * (1 - μ.real s) = 0 := by rw [mul_sub,mul_one,hl,sub_self]
  rcases mul_eq_zero.mp hp with hz | hz
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp ((measureReal_eq_zero_iff).mp hz))
  · rw [← probReal_compl_eq_one_sub hs] at hz
    exact Or.inl (ae_iff.mpr ((measureReal_eq_zero_iff).mp hz))

end Current
end XY

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
end
