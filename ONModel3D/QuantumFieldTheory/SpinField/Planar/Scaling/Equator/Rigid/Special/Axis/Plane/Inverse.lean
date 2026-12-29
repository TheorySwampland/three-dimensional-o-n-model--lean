module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane.Gram
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Continue the Laplace-vector inversion through the right half-plane.
The branch of each power is fixed by the positive real calculation. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane

open Filter Set Complex
open scoped Topology

variable {q : ℝ}

theorem positive_inv {z : ℂ} (hz : 0 < z.re) : 0 < z⁻¹.re := by
  rw [inv_re]
  exact div_pos hz (normSq_pos.mpr fun h => hz.ne (by rw [h,zero_re]))

theorem continue_positive {f g : ℂ → H q}
    (hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re})
    (hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re})
    (hr : ∀ a : ℝ, 0 < a → f a = g a) :
    EqOn f g {z : ℂ | 0 < z.re} := by
  have ht : Tendsto ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [ofReal_one] using
        (continuous_ofReal.tendsto (1:ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 1))
    exact eventually_mem_nhdsWithin.mono fun t ha => ofReal_ne_one.mpr (ne_of_gt ha)
  exact hf.eqOn_of_preconnected_of_frequently_eq hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1:ℂ) ∈ {z : ℂ | 0 < z.re} by simp)
    (ht.frequently (eventually_mem_nhdsWithin.mono fun a ha => hr _ (one_pos.trans ha)).frequently)

theorem inversion (hq : 0 < q) :
    ∃ U : H q →L[ℂ] H q, ‖U‖ ≤ 1 ∧
      ∀ z : ℂ, 0 < z.re → U (wave q z) = z ^ (-(q:ℂ)) • wave q z⁻¹ := by
  obtain ⟨U,hu,h⟩ := gram hq
  let f := fun z => U (wave q z)
  let g := fun z : ℂ => z ^ (-(q:ℂ)) • wave q z⁻¹
  have hf : AnalyticOnNhd ℂ f {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
    intro z hz
    exact (U.differentiableAt.comp z (analytic hq z hz).differentiableAt).differentiableWithinAt
  have hg : AnalyticOnNhd ℂ g {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
    intro z hz
    have hs : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hz)
    have hd : DifferentiableAt ℂ (wave q) z⁻¹ :=
      (analytic hq _ (positive_inv hz)).differentiableAt
    exact ((differentiableAt_id.cpow_const hs).smul
      (hd.comp z (differentiableAt_id.inv (slitPlane_ne_zero hs)))).differentiableWithinAt
  have hr (a : ℝ) (ha : 0 < a) : f a = g a := by
    unfold f g
    rw [h a ha,ofReal_cpow ha.le,ofReal_neg,ofReal_inv]
  exact ⟨U,hu,fun _ hz => continue_positive hf hg hr hz⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Plane
