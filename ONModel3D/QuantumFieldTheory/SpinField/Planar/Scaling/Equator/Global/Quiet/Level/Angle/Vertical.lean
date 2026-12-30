module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic.Linarith

/-! A short analytic orbit tests a longer path. If an imaginary shift may
move between the two entries of the pairing, the identity persists on
real orbits. This gives a holomorphic scalar test at every interior point,
even when the available strip width depends on the test. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Complex Filter Set
open scoped InnerProductSpace ComplexConjugate Topology

private theorem axis_agree {a : ℝ} (ha : 0 < a) {F G : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a})
    (hc : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a})
    (hd' : DifferentiableOn ℂ G {z | 0 < z.im ∧ z.im < a})
    (hc' : ContinuousOn G {z | 0 ≤ z.im ∧ z.im ≤ a})
    (he : ∀ s ∈ Ioo 0 a, F (s * I) = G (s * I)) (t : ℝ) : F t = G t := by
  let D := {z : ℂ | 0 < z.im ∧ z.im < a}
  let K := {z : ℂ | 0 ≤ z.im ∧ z.im ≤ a}
  have ho : IsOpen D := (isOpen_lt continuous_const continuous_im).inter
    (isOpen_lt continuous_im continuous_const)
  have hmid : a/2 ∈ Ioo 0 a := ⟨half_pos ha,half_lt_self ha⟩
  have h : EqOn F G D := by
    refine (hd.analyticOnNhd ho).eqOn_of_preconnected_of_frequently_eq (hd'.analyticOnNhd ho)
      ((convex_halfSpace_im_gt 0).inter (convex_halfSpace_im_lt a)).isPreconnected
      (z₀ := ((a/2:ℝ) : ℂ) * I) (by simpa [D] using hmid) ?_
    have ht : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[≠] (a/2)) (𝓝[≠] (((a/2:ℝ) : ℂ)*I)) := by
      refine tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_ofReal.mul_const I).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact fun e => hs (ofReal_injective (mul_right_cancel₀ I_ne_zero e))
    exact ht.frequently ((eventually_nhdsWithin_of_eventually_nhds
      (isOpen_Ioo.eventually_mem hmid)).mono he).frequently
  let p (r : ℝ) := (t:ℂ)+r*I
  have hp : Continuous p := by unfold p; fun_prop
  have hm : MapsTo p (Icc 0 a) K := fun _ h => by simpa [p,K] using h
  have hx : EqOn (F ∘ p) (G ∘ p) (Ioo 0 a) := fun _ hr => h (by simpa [D,p] using hr)
  have hx' := hx.of_subset_closure (hc.comp hp.continuousOn hm) (hc'.comp hp.continuousOn hm)
    Ioo_subset_Icc_self (by rw [closure_Ioo ha.ne]) (left_mem_Icc.mpr ha.le)
  simpa [p] using hx'

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U : ℝ → E ≃ₗᵢ[ℂ] E} {g : ℝ → E} {d a : ℝ} {x : E} {F : ℂ → E}

/-- A segment on which the test vector has an analytic orbit, acting
symmetrically on an angular path. -/
structure ShortOrbit (U : ℝ → E ≃ₗᵢ[ℂ] E) (g : ℝ → E) (d : ℝ) (x : E) (a : ℝ) (F : ℂ → E) : Prop where
  pos : 0 < a
  hol : DifferentiableOn ℂ F {z | 0 < z.im ∧ z.im < a}
  cont : ContinuousOn F {z | 0 ≤ z.im ∧ z.im ≤ a}
  real : ∀ t : ℝ, F t = U t x
  move : ∀ r s v : ℝ, 0 ≤ r → 0 ≤ s → r+s ≤ d → 0 ≤ v → v+s ≤ a →
    ⟪g (r+s),F (v*I)⟫_ℂ = ⟪g r,F ((v+s:ℝ)*I)⟫_ℂ

theorem ShortOrbit.real_move (h : ShortOrbit U g d x a F) (hu : ∀ t y, U (-t) (U t y) = y)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hd : r+s ≤ d) (ha : s < a) (t : ℝ) :
    ⟪x,U t (g (r+s))⟫_ℂ = star ⟪g r,F ((-t:ℝ) + s*I)⟫_ℂ := by
  have he : ⟪g (r+s),F (-t : ℝ)⟫_ℂ = ⟪g r,F ((-t:ℝ) + s*I)⟫_ℂ := by
    let q := fun z : ℂ => z+s*I
    have hi (z : ℂ) : (q z).im = z.im+s := by simp [q]
    refine axis_agree (F := fun z => ⟪g (r+s),F z⟫_ℂ) (G := fun z => ⟪g r,F (q z)⟫_ℂ)
      (sub_pos.mpr ha) ?_ ?_ ?_ ?_ ?_ (-t)
    · exact (innerSL ℂ _).differentiable.comp_differentiableOn
        (h.hol.mono fun _ hz => ⟨hz.1,hz.2.trans_le (sub_le_self _ hs)⟩)
    · exact (innerSL ℂ _).continuous.comp_continuousOn
        (h.cont.mono fun _ hz => ⟨hz.1,hz.2.trans (sub_le_self _ hs)⟩)
    · refine (innerSL ℂ _).differentiable.comp_differentiableOn
        (h.hol.comp (show Differentiable ℂ q from differentiable_id.add_const _).differentiableOn ?_)
      intro z hz
      change 0 < (q z).im ∧ (q z).im < a
      rw [hi]
      exact ⟨add_pos_of_pos_of_nonneg hz.1 hs,lt_sub_iff_add_lt.mp hz.2⟩
    · refine (innerSL ℂ _).continuous.comp_continuousOn
        (h.cont.comp (show Continuous q from continuous_id.add continuous_const).continuousOn ?_)
      intro z hz
      change 0 ≤ (q z).im ∧ (q z).im ≤ a
      rw [hi]
      exact ⟨add_nonneg hz.1 hs,le_sub_iff_add_le.mp hz.2⟩
    · intro v hv
      simpa only [q,ofReal_add,add_mul] using h.move r s v hr hs hd hv.1.le (le_sub_iff_add_le.mp hv.2.le)
  rw [← he,h.real,← starRingEnd_apply,inner_conj_symm]
  exact ((U (-t)).inner_map_map x (U t (g (r+s)))).symm.trans (by rw [hu])

/-- Continue the test locally from a slightly lower angle. -/
theorem ShortOrbit.differentiable (h : ShortOrbit U g d x a F) (hu : ∀ t y, U (-t) (U t y) = y) :
    DifferentiableOn ℂ (fun z : ℂ => ⟪x,U z.re (g z.im)⟫_ℂ) {z | 0 < z.im ∧ z.im < d} := by
  intro z hz
  obtain ⟨s,hs,hs'⟩ := exists_between (lt_min hz.1 h.pos)
  let r := z.im - s
  have hr : 0 ≤ r := sub_nonneg.mpr (hs'.le.trans (min_le_left _ _))
  let k := fun w : ℂ => ⟪g r,F (-w-r*I)⟫_ℂ
  have hk : DifferentiableAt ℂ k (conj z) := by
    have ho : IsOpen {w : ℂ | 0 < w.im ∧ w.im < a} :=
      (isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_im continuous_const)
    have hm : -conj z-r*I ∈ {w : ℂ | 0 < w.im ∧ w.im < a} := by
      simpa [r] using And.intro hs (hs'.trans_le (min_le_right _ _))
    exact (innerSL ℂ _).differentiableAt.comp _
      ((h.hol.differentiableAt (ho.mem_nhds hm)).comp (f := fun w : ℂ => -w-r*I)
        (conj z) (differentiableAt_id.neg.sub_const _))
  apply DifferentiableAt.differentiableWithinAt
  refine (differentiableAt_star_conj_iff.mpr hk).congr_of_eventuallyEq ?_
  have hm : z.im ∈ Ioo r (min (r+a) d) :=
    ⟨sub_lt_self _ hs,lt_min (by unfold r; linarith only [hs'.trans_le (min_le_right _ _)]) hz.2⟩
  filter_upwards [(continuous_im.tendsto z).eventually (isOpen_Ioo.eventually_mem hm)] with w hw
  have hw' : w.im-r < a := by linarith only [hw.2.trans_le (min_le_left _ _)]
  have hd : r+(w.im-r) ≤ d := by rw [add_sub_cancel]; exact hw.2.le.trans (min_le_right _ _)
  have he := h.real_move hu hr (sub_nonneg.mpr hw.1.le) hd hw' w.re
  rw [add_sub_cancel] at he
  have hq : -conj w-r*I = ((-w.re:ℝ):ℂ) + ((w.im-r:ℝ):ℂ)*I := by
    apply Complex.ext <;> simp
  change _ = star ⟪g r,F (-conj w-r*I)⟫_ℂ
  rwa [hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
