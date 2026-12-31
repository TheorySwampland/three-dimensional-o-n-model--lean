module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Source
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Equality of all moments determines every oscillatory test when
the two Laplace transforms are finite near the origin. Their radii
of convergence may depend on the projection. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

namespace Spherical

variable {Ω : Type*} [MeasurableSpace Ω] {A B : Measure Ω} {X : Ω → ℝ}

/-- Real Laplace germs of the two finite tilted laws agree. -/
theorem local_mgf (ha : 0 ∈ interior (integrableExpSet X A))
    (hb : 0 ∈ interior (integrableExpSet X B))
    (he : ∀ n : ℕ, (∫ ω, X ω ^ n ∂A) = ∫ ω, X ω ^ n ∂B) :
    mgf X A =ᶠ[𝓝 0] mgf X B := by
  have h₁ := (hasFPowerSeriesAt_mgf ha).eventually_hasSum_sub
  have h₂ := (hasFPowerSeriesAt_mgf hb).eventually_hasSum_sub
  simp only [zero_mul,Real.exp_zero,mul_one] at h₁ h₂
  simp only [he] at h₁
  filter_upwards [h₁,h₂] with t h₃ h₄ using h₃.unique h₄

theorem complex_eq (ha : 0 ∈ interior (integrableExpSet X A))
    (hb : 0 ∈ interior (integrableExpSet X B))
    (he : ∀ n : ℕ, (∫ ω, X ω ^ n ∂A) = ∫ ω, X ω ^ n ∂B) (t : ℝ) :
    complexMGF X A ((t:ℂ)*Complex.I) = complexMGF X B ((t:ℂ)*Complex.I) := by
  let D (ρ : Measure Ω) := interior (integrableExpSet X ρ)
  let S := Complex.reLm ⁻¹' (D A ∩ D B)
  have hs : IsPreconnected S :=
    ((convex_integrableExpSet.interior.inter convex_integrableExpSet.interior).linear_preimage
      Complex.reLm).isPreconnected
  have h₁ : AnalyticOnNhd ℂ (complexMGF X A) S := fun _ hz => analyticAt_complexMGF hz.1
  have h₂ : AnalyticOnNhd ℂ (complexMGF X B) S := fun _ hz => analyticAt_complexMGF hz.2
  have hi (u : ℝ) : (u : ℂ) * Complex.I ∈ S := by
    change ((u : ℂ) * Complex.I).re ∈ D A ∩ D B
    simpa using (show (0 : ℝ) ∈ D A ∩ D B from ⟨ha,hb⟩)
  have h₀ : (0 : ℂ) ∈ S := by simpa using hi 0
  have ht : Tendsto (fun u : ℝ => (u : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · exact (Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left
        nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact Complex.ofReal_ne_zero.mpr hx
  refine h₁.eqOn_of_preconnected_of_frequently_eq h₂ hs h₀
    (ht.frequently (Eventually.frequently ?_)) (hi t)
  filter_upwards [(local_mgf ha hb he).filter_mono nhdsWithin_le_nhds] with u hu
  rw [complexMGF_ofReal,complexMGF_ofReal,hu]

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
