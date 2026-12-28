module

public import ONModel3D.QuantumFieldTheory.SpinField.Definition
public import Mathlib.Probability.Moments.MGFAnalytic
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.FieldUnique
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! A real source germ for each two-color Schwartz window determines
one magnetic law. No exponential estimate away from zero is required. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

abbrev Source := SpinTest 2 → ℝ → ℝ

/-- The prescribed source values near the origin are true exponential
moments. The size of the neighborhood may depend on the window. -/
def Generates (G : Source) (μ : FieldLaw 2) : Prop :=
  ∀ f : SpinTest 2, ∀ᶠ t : ℝ in 𝓝 0,
    t ∈ integrableExpSet (fun ω : Field 2 => ω f) μ.toMeasure ∧
    mgf (fun ω : Field 2 => ω f) μ.toMeasure t = G f t

variable {G : Source} {μ ν : FieldLaw 2}

theorem Generates.interior_zero (h : Generates G μ) (f : SpinTest 2) :
    0 ∈ interior (integrableExpSet (fun ω : Field 2 => ω f) μ.toMeasure) :=
  mem_interior_iff_mem_nhds.mpr ((h f).mono fun _ ht => ht.1)

theorem Generates.moment (h : Generates G μ) (f : SpinTest 2) (n : ℕ) :
    (∫ ω, (ω f) ^ n ∂μ.toMeasure) = iteratedDeriv n (G f) 0 := by
  have he : mgf (fun ω : Field 2 => ω f) μ.toMeasure =ᶠ[𝓝 0] G f :=
    (h f).mono fun _ ht => ht.2
  exact (iteratedDeriv_mgf_zero (h.interior_zero f) n).symm.trans (he.iteratedDeriv_eq n)

/-- The two complex transforms are analytic on a common vertical
strip. Equality of the real germs gives equality on its imaginary axis. -/
theorem Generates.projection (h : Generates G μ) (h' : Generates G ν) (f : SpinTest 2) :
    μ.toMeasure.map (fun ω => ω f) = ν.toMeasure.map (fun ω => ω f) := by
  let X := fun ω : Field 2 => ω f
  let D (ρ : FieldLaw 2) := interior (integrableExpSet X ρ.toMeasure)
  let S := Complex.reLm ⁻¹' (D μ ∩ D ν)
  have hs : IsPreconnected S :=
    ((convex_integrableExpSet.interior.inter convex_integrableExpSet.interior).linear_preimage
      Complex.reLm).isPreconnected
  have ha : AnalyticOnNhd ℂ (complexMGF X μ.toMeasure) S :=
    fun _ hz => analyticAt_complexMGF hz.1
  have hb : AnalyticOnNhd ℂ (complexMGF X ν.toMeasure) S :=
    fun _ hz => analyticAt_complexMGF hz.2
  have hi (t : ℝ) : (t : ℂ) * Complex.I ∈ S := by
    change ((t : ℂ) * Complex.I).re ∈ D μ ∩ D ν
    simpa using (show (0 : ℝ) ∈ D μ ∩ D ν from ⟨h.interior_zero f, h'.interior_zero f⟩)
  have h0 : (0 : ℂ) ∈ S := by simpa using hi 0
  have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact Complex.ofReal_ne_zero.mpr hx
  have he : ∃ᶠ z in 𝓝[≠] (0 : ℂ), complexMGF X μ.toMeasure z = complexMGF X ν.toMeasure z := by
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [(h f).filter_mono nhdsWithin_le_nhds,
      (h' f).filter_mono nhdsWithin_le_nhds] with t hu hv
    rw [complexMGF_ofReal, complexMGF_ofReal, hu.2.trans hv.2.symm]
  have hX : Measurable X := (continuous_eval_const f).measurable
  apply Measure.ext_of_charFun
  funext t
  rw [← complexMGF_mul_I hX.aemeasurable, ← complexMGF_mul_I hX.aemeasurable]
  exact ha.eqOn_of_preconnected_of_frequently_eq hb hs h0 he (hi t)

theorem Generates.unique (h : Generates G μ) (h' : Generates G ν) : μ = ν :=
  OrderedPhase.fieldLaw_ext_of_map_eval (h.projection h')

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference
