module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Reach
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Membership in a closed subspace propagates from an initial
segment of imaginary angles to the entire real orbit and the other
edge. Conversely, invariance along the real orbit suffices to
retain membership after any allowed turn. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar

open Complex Filter Set
open scoped Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {K : Submodule ℂ H} [K.HasOrthogonalProjection]
    {U : ℝ → H →ₗᵢ[ℂ] H} {x y : H} {a b : ℝ}

theorem propagate (h₀ : ∀ x, U 0 x = x) (h : Reach (fun t => U t) x y a)
    (hb : 0 < b) (ha : b ≤ a)
    (hs : ∀ s ∈ Ioo 0 b, ∃ z ∈ K, Reach (fun t => U t) x z s) :
    (∀ t, U t x ∈ K) ∧ y ∈ K := by
  obtain ⟨F,hd,hc,hB,hx,hy⟩ := h
  let D := {z : ℂ | 0 < z.im ∧ z.im < a}
  let S := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ a}
  let G := K.starProjection ∘ F
  have hg : DifferentiableOn ℂ G D := K.starProjection.differentiable.comp_differentiableOn hd
  have hg' : ContinuousOn G S := K.starProjection.continuous.comp_continuousOn hc
  have ho : IsOpen D := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hmid : b/2 ∈ Ioo 0 b := ⟨half_pos hb,half_lt_self hb⟩
  have he (s) (ht : s ∈ Ioo 0 b) : G (s*I) = F (s*I) := by
    obtain ⟨z,hz,hz'⟩ := hs s ht
    have hv := Reach.value hd hc hB hx hz' ht.1 (ht.2.le.trans ha) 0
    rw [ofReal_zero,zero_add,h₀] at hv
    exact Submodule.starProjection_eq_self_iff.mpr (hv.symm ▸ hz)
  have hgD : EqOn G F D := by
    refine (hg.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hd.analyticOnNhd ho)
      ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt a)).isPreconnected
      (z₀ := ((b/2:ℝ) : ℂ) * I) (by simpa [D] using And.intro hmid.1 (hmid.2.trans_le ha)) ?_
    have ht : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[≠] (b/2)) (𝓝[≠] (((b/2:ℝ) : ℂ)*I)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_ofReal.mul_const I).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with s h
      exact fun e => h (ofReal_injective (mul_right_cancel₀ I_ne_zero e))
    exact ht.frequently ((eventually_nhdsWithin_of_eventually_nhds
      (isOpen_Ioo.eventually_mem hmid)).mono he).frequently
  have hm (t : ℝ) (s : ℝ) (hs : s ∈ Icc 0 a) : F (t+s*I) ∈ K := by
    let p (r : ℝ) := (t:ℂ)+r*I
    have hp : Continuous p := continuous_const.add (continuous_ofReal.mul_const I)
    have hv : MapsTo p (Icc 0 a) S := fun _ h => by simpa [p,S] using h
    have ht : EqOn (G ∘ p) (F ∘ p) (Ioo 0 a) := fun _ hr => hgD (by simpa [D,p] using hr)
    exact Submodule.starProjection_eq_self_iff.mp (ht.of_subset_closure
      (hg'.comp hp.continuousOn hv) (hc.comp hp.continuousOn hv)
      Ioo_subset_Icc_self (by rw [closure_Ioo (hb.trans_le ha).ne]) hs)
  constructor
  · intro t
    simpa only [ofReal_zero,zero_mul,add_zero,hx] using hm t 0 (left_mem_Icc.mpr (hb.le.trans ha))
  simpa only [hy,h₀] using hm 0 a (right_mem_Icc.mpr (hb.le.trans ha))

omit [CompleteSpace H] in
theorem retain (h₀ : ∀ x, U 0 x = x) (h : Reach (fun t => U t) x y a)
    (ha : 0 < a) (hx : ∀ t, U t x ∈ K) : y ∈ K := by
  obtain ⟨F,hd,hc,⟨C,hC⟩,hx',hy⟩ := h
  have he := strip_agree (f := K.starProjection ∘ F) ha
    (K.starProjection.differentiable.comp_differentiableOn hd)
    (K.starProjection.continuous.comp_continuousOn hc)
    ⟨‖K.starProjection‖*C,fun z hs ht => (K.starProjection.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hC z hs ht) (norm_nonneg _))⟩
    hd hc ⟨C,hC⟩ (fun t => Submodule.starProjection_eq_self_iff.mpr ((hx' t).symm ▸ hx t))
    (z := ((0:ℝ):ℂ) + a*I) (by simp [ha.le]) (by simp)
  simp only [Function.comp_apply,hy,h₀] at he
  exact Submodule.starProjection_eq_self_iff.mp he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Scalar
