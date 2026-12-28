module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Mixture

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-! The charge mixture on an arbitrary continuum record. Vanishing
on every sector implies vanishing for the reference measure as soon
as the corresponding implication holds for measurable sets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory ProbabilityTheory
open scoped Topology

variable {Γ ι Ω : Type*} [Countable Γ] [MeasurableSpace Γ] [MeasurableSingletonClass Γ]
  [MeasurableSpace Ω] {w : ProbabilityMeasure Γ} {N : Γ → ProbabilityMeasure Ω}
  {M : Measure Ω} {l : Filter ι} {V : ι → Γ → ProbabilityMeasure Spin}
  {X : ι → Reading} {f : Ω → ℝ}

def barycenter (w : ProbabilityMeasure Γ) (N : Γ → ProbabilityMeasure Ω) :=
  w.toMeasure.bind (fun k => (N k).toMeasure)

omit [MeasurableSingletonClass Γ] in
instance (w : ProbabilityMeasure Γ) (N : Γ → ProbabilityMeasure Ω) :
    IsProbabilityMeasure (barycenter w N) :=
  isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
    (.of_forall fun k => (N k).property)

theorem barycenter_ac (hw : ∀ k, 0 < w.toMeasure.real {k})
    (hc : ∀ E, MeasurableSet E → (∀ k, (N k).toMeasure E = 0) → M E = 0) :
    M ≪ barycenter w N := by
  apply Measure.AbsolutelyContinuous.mk
  intro E he hz
  rw [barycenter,Measure.bind_apply he (measurable_of_countable _).aemeasurable,
    lintegral_eq_zero_iff (measurable_of_countable _)] at hz
  refine hc E he fun k => ?_
  by_contra hk
  have ht : w.toMeasure {k} = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hk) (ae_iff.mp hz)
  exact (measureReal_ne_zero_iff (measure_ne_top _ _)).mp (hw k).ne' ht

theorem barycenter_integral (w : ProbabilityMeasure Γ) (N : Γ → ProbabilityMeasure Ω)
    (hf : Measurable f) (hb : ∀ ω, f ω ∈ Set.Icc (0:ℝ) 1) :
    (∫ ω, f ω ∂barycenter w N) = ∑' k, w.toMeasure.real {k} * ∫ ω, f ω ∂(N k).toMeasure := by
  let κ : Kernel Γ Ω := ⟨fun k => (N k).toMeasure,measurable_of_countable _⟩
  have ha (ω) : ‖f ω‖ ≤ 1 := (Real.norm_of_nonneg (hb ω).1).trans_le (hb ω).2
  have ht : Integrable (fun k => ∫ ω, f ω ∂(N k).toMeasure) w.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    refine .of_forall fun k => ?_
    simpa using norm_integral_le_of_norm_le_const
      (μ := (N k).toMeasure) (f := f) (C := 1) (.of_forall ha)
  have hi : Integrable f (barycenter w N) :=
    .of_bound hf.aestronglyMeasurable 1 (.of_forall ha)
  refine Eq.trans ?_ (integral_countable ht)
  exact Kernel.integral_comp (a := ()) (κ := Kernel.const Unit w.toMeasure) (η := κ)
    (f := f) hi

theorem barycenter_limit (w : ProbabilityMeasure Γ) (hx : ∀ i, Valid (X i))
    (hf : Measurable f) (hb : ∀ ω, f ω ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ k, Tendsto (fun i => ∫ σ, X i σ ∂(V i k).toMeasure) l
      (𝓝 (∫ ω, f ω ∂(N k).toMeasure))) :
    Tendsto (fun i => ∫ σ, X i σ ∂mix w (V i)) l (𝓝 (∫ ω, f ω ∂barycenter w N)) := by
  simp_rw [mix_integral w _ (hx _),barycenter_integral w N hf hb]
  exact tendsto_tsum_of_dominated_convergence (mix_summable w)
    (fun k => (h k).const_mul (w.toMeasure.real {k}))
    (.of_forall fun i => mix_bound w (V i) (hx i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
