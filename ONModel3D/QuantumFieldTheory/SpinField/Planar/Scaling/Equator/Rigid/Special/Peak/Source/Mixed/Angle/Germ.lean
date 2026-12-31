module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Angle.Definition
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star

/-! A real identity on one interval fixes a holomorphic germ.
The germ continues along a connected subset, including its endpoints. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle

open Complex Filter Set
open scoped Classical Topology

variable {f g : ℂ → ℂ}

theorem real_germ {x : ℝ} (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ t : ℝ in 𝓝 x, f t = g t) : f =ᶠ[𝓝 (x:ℂ)] g := by
  apply (hf.frequently_eq_iff_eventually_eq hg).mp
  have ht : Tendsto (fun r : ℝ => (r:ℂ)) (𝓝[>] x) (𝓝[≠] (x:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto x).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact fun he => (show x < y from hy).ne' (Complex.ofReal_injective he)
  exact ht.frequently <| (h.filter_mono nhdsWithin_le_nhds).frequently

theorem along {S : Set ℂ} {a b : ℂ} (hS : IsPreconnected S)
    (hf : AnalyticOnNhd ℂ f S) (hg : AnalyticOnNhd ℂ g S)
    (ha : a ∈ S) (hb : b ∈ S) (h : f =ᶠ[𝓝 a] g) : f =ᶠ[𝓝 b] g := by
  obtain ⟨r,hr,hu⟩ := Metric.mem_nhds_iff.mp
    ((hf b hb).eventually_analyticAt.and (hg b hb).eventually_analyticAt)
  let U := S ∪ Metric.ball b r
  have hc : IsPreconnected U := IsPreconnected.union b hb (Metric.mem_ball_self hr)
    hS (convex_ball b r).isPreconnected
  have hf' : AnalyticOnNhd ℂ f U := fun z hz => hz.elim (hf z) (fun h => (hu h).1)
  have hg' : AnalyticOnNhd ℂ g U := fun z hz => hz.elim (hg z) (fun h => (hu h).2)
  have he := hf'.eqOn_of_preconnected_of_eventuallyEq hg' hc (Or.inl ha : a ∈ U) h
  filter_upwards [Metric.ball_mem_nhds b hr] with z hz
  exact he (Or.inr hz)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Angle
end
