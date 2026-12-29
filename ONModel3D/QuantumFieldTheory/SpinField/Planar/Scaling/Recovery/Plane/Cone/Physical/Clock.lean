module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Ray.Time
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical

open Filter MeasureTheory Set Complex
open Scaling.Equator.Loop.Time
open NonGaussian (betaChi)
open scoped Topology InnerProductSpace

private theorem upper_zero_of_heat {f : ℂ → ℂ}
    (hd : DifferentiableOn ℂ f {w : ℂ | 0 < w.im})
    (hc : ContinuousOn f {w : ℂ | 0 ≤ w.im})
    (hh : ∀ s : ℝ, 0 < s → f ((s : ℂ)*I) = 0)
    {z : ℂ} (hz : 0 ≤ z.im) : f z = 0 := by
  let P : Set ℂ := {w : ℂ | 0 < w.im}
  have ho : IsOpen P := isOpen_lt continuous_const continuous_im
  have ha : AnalyticOnNhd ℂ f P := hd.analyticOnNhd ho
  have hline : Tendsto (fun s : ℝ => (s : ℂ)*I) (𝓝[>] (1 : ℝ)) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h : ContinuousAt (fun s : ℝ => (s : ℂ)*I) 1 := by fun_prop
      simpa only [ofReal_one,one_mul] using h.tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : (1 : ℝ) < s := hs
    change (s : ℂ)*I ≠ I
    intro he
    have h : s = 1 := by simpa using congrArg Complex.im he
    exact hs'.ne h.symm
  have hf : ∃ᶠ w in 𝓝[≠] I, f w = 0 := by
    apply hline.frequently
    apply Eventually.frequently
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hh s (zero_lt_one.trans (show (1 : ℝ) < s from hs))
  have hzero : EqOn f 0 P :=
    ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected (by simp [P]) hf
  have hcl : closure P = {w : ℂ | 0 ≤ w.im} := closure_setOfPred_lt_im 0
  have hz' : z ∈ closure P := hcl.symm ▸ (show z ∈ {w : ℂ | 0 ≤ w.im} from hz)
  have hc' : ContinuousOn f (closure P) := hcl.symm ▸ hc
  exact hzero.of_subset_closure hc' continuousOn_const subset_closure Subset.rfl hz'

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (hν : IsFreeBoundaryState betaChi ν)
    {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index} {t : ℕ → ℝ}
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) (ht : Tendsto t U atTop)

/-- Commutation with every strictly positive physical heat operator implies
commutation throughout the closed upper half-plane. -/
theorem clock_commute
    {A : Light.Plane.Hilbert hν hv ht →L[ℂ] Light.Plane.Hilbert hν hv ht}
    (h : ∀ s : ℝ, 0 < s → Commute A (Light.Plane.time hν hv ht ((s : ℂ)*I)))
    {z : ℂ} (hz : 0 ≤ z.im) : Commute A (Light.Plane.time hν hv ht z) := by
  show A * Light.Plane.time hν hv ht z = Light.Plane.time hν hv ht z * A
  apply ContinuousLinearMap.ext
  intro x
  change A (Light.Plane.time hν hv ht z x) = Light.Plane.time hν hv ht z (A x)
  apply ext_inner_left ℂ
  intro y
  let f (w : ℂ) := ⟪A.adjoint y,Light.Plane.time hν hv ht w x⟫_ℂ -
    ⟪y,Light.Plane.time hν hv ht w (A x)⟫_ℂ
  have hd : DifferentiableOn ℂ f {w : ℂ | 0 < w.im} :=
    (Light.Plane.time_holomorphic hν hv ht (A.adjoint y) x).sub
      (Light.Plane.time_holomorphic hν hv ht y (A x))
  have hc : ContinuousOn f {w : ℂ | 0 ≤ w.im} :=
    ((innerSL ℂ (A.adjoint y)).continuous.comp_continuousOn
      (Light.Plane.time_continuous hν hv ht x)).sub
      ((innerSL ℂ y).continuous.comp_continuousOn (Light.Plane.time_continuous hν hv ht (A x)))
  have hh (s : ℝ) (hs : 0 < s) : f ((s : ℂ)*I) = 0 := by
    have he : A (Light.Plane.time hν hv ht ((s : ℂ)*I) x) =
        Light.Plane.time hν hv ht ((s : ℂ)*I) (A x) :=
      DFunLike.congr_fun (h s hs).eq x
    dsimp only [f]
    rw [ContinuousLinearMap.adjoint_inner_left,he,sub_self]
  apply sub_eq_zero.mp
  simpa only [f,ContinuousLinearMap.adjoint_inner_left] using upper_zero_of_heat hd hc hh hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Physical
end
