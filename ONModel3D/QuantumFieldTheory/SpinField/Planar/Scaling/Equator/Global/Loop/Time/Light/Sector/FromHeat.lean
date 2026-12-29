module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Dynamics
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Holomorphic
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex

/-! # A closed sector determined by its positive heat evolution -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Sector

open Filter Set Complex Ultra
open scoped Topology InnerProductSpace

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℂ (E i)] [∀ i, CompleteSpace (E i)]

/-- Invariance at strictly positive imaginary times determines invariance
throughout the closed upper half-plane. -/
theorem dynamics_mem_of_heat (D : Flow E) (V : Ultrafilter ι) {n : ι → ℕ}
    (hn : Tendsto n V atTop) (K : Submodule ℂ (D.regular V)) (hK : IsClosed (K : Set (D.regular V)))
    (hheat : ∀ t : ℝ, 0 < t → ∀ x ∈ K, D.dynamics V ((t : ℂ) * I) x ∈ K)
    {z : ℂ} (hz : 0 ≤ z.im) {x : D.regular V} (hx : x ∈ K) :
    D.dynamics V z x ∈ K := by
  have hKK : Kᗮᗮ = K :=
    K.orthogonal_orthogonal_eq_closure.trans hK.submodule_topologicalClosure_eq
  rw [← hKK, Submodule.mem_orthogonal]
  intro y hy
  let f (w : ℂ) := ⟪y, D.dynamics V w x⟫_ℂ
  let P : Set ℂ := {w : ℂ | 0 < w.im}
  have ho : IsOpen P := isOpen_lt continuous_const continuous_im
  have ha : AnalyticOnNhd ℂ f P := (D.holomorphic V hn y x).analyticOnNhd ho
  have hheat_zero (t : ℝ) (ht : 0 < t) : f ((t : ℂ) * I) = 0 :=
    Submodule.inner_left_of_mem_orthogonal (hheat t ht x hx) hy
  have hline : Tendsto (fun t : ℝ => (t : ℂ) * I) (𝓝[>] (1 : ℝ)) (𝓝[≠] I) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun t : ℝ => (t : ℂ) * I) 1 := by fun_prop
      simpa only [ofReal_one, one_mul] using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have ht' : (1 : ℝ) < t := ht
      change (t : ℂ) * I ≠ I
      intro he
      have he' : t = 1 := by simpa using congrArg Complex.im he
      exact ht'.ne he'.symm
  have hf : ∃ᶠ w in 𝓝[≠] I, f w = 0 := by
    refine hline.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hheat_zero t (zero_lt_one.trans (show (1 : ℝ) < t from ht))
  have hzero : EqOn f 0 P :=
    ha.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected (by simp [P]) hf
  have hc : ContinuousOn f (closure P) := by
    rw [show closure P = {w : ℂ | 0 ≤ w.im} from closure_setOfPred_lt_im 0]
    exact (innerSL ℂ y).continuous.comp_continuousOn (D.dynamics_continuous V x)
  have hz' : z ∈ closure P := by
    rw [show closure P = {w : ℂ | 0 ≤ w.im} from closure_setOfPred_lt_im 0]
    exact hz
  exact hzero.of_subset_closure hc continuousOn_const subset_closure Subset.rfl hz'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Light.Sector
end
