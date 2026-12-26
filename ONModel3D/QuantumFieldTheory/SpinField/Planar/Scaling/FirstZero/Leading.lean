module
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Leading.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Hurwitz

/-! Local uniform convergence preserves the reciprocal height of the
first positive imaginary zero. A compact zero-free segment controls
the upper bound. For the lower bound each zero of the limit attracts
nearby zeros which, by the axis hypothesis, stay on the imaginary axis. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Filter
open scoped Topology

variable {ι : Type*} {L : Filter ι} {F : ι → ℂ → ℂ} {f : ℂ → ℂ} {a : ℝ}

theorem segment_nonzero (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) (ha : leading f < a) :
    ∀ t ∈ Set.Icc 0 (Real.sqrt a)⁻¹, f (Complex.I * (t : ℂ)) ≠ 0 := by
  intro t ht hz
  rcases ht.1.eq_or_lt with he | hp
  · subst t
    exact h0 (by simpa using hz)
  have h := inv_sq_le_leading hf h0 (w := Complex.I * (t : ℂ))
    (by simp) (by simpa using hp) hz
  rw [Complex.I_mul_im, Complex.ofReal_re] at h
  have hs := Real.sqrt_pos.mpr ((leading_nonneg f).trans_lt ha)
  exact ha.not_ge (((Real.sqrt_le_left (inv_pos.mpr hp).le).mp
    ((le_inv_comm₀ hp hs).mp ht.2)).trans h)

theorem leading_le_of_segment (ha : 0 < a)
    (hn : ∀ t ∈ Set.Icc 0 (Real.sqrt a)⁻¹, f (Complex.I * (t : ℂ)) ≠ 0) :
    leading f ≤ a := by
  refine leading_le ha.le fun u hu hz => ?_
  by_contra! he
  have hh := hn (Real.sqrt u)⁻¹ ⟨(inv_pos.mpr (Real.sqrt_pos.mpr hu)).le,
    inv_anti₀ (Real.sqrt_pos.mpr ha) (Real.sqrt_le_sqrt he.le)⟩
  rw [Complex.ofReal_inv, ← div_eq_mul_inv] at hh
  exact hh hz

theorem leading_eventually_le (ht : TendstoLocallyUniformly F f L) (hf : Continuous f)
    (h0 : f 0 ≠ 0) (ha : leading f < a) : ∀ᶠ i in L, leading (F i) ≤ a := by
  let g (t : ℝ) := Complex.I * (t : ℂ)
  have hg : Continuous g := continuous_const.mul Complex.continuous_ofReal
  have hc := ht.comp g hg
  have hn := segment_nonzero hf.continuousAt h0 ha
  have he : ∀ᶠ p : ι × ℝ in L ×ˢ 𝓝ˢ (Set.Icc 0 (Real.sqrt a)⁻¹), F p.1 (g p.2) ≠ 0 := by
    refine isCompact_Icc.mem_prod_nhdsSet_of_forall fun t ht' => ?_
    have hl : Tendsto (fun p : ι × ℝ => F p.1 (g p.2)) (L ×ˢ 𝓝 t) (𝓝 (f (g t))) :=
      (((hf.comp hg).tendsto t).comp tendsto_snd).congr_uniformity
        (tendstoLocallyUniformly_iff_forall_tendsto.mp hc t)
    exact hl.eventually_ne (hn t ht')
  exact he.curry.mono fun _ hi =>
    leading_le_of_segment ((leading_nonneg f).trans_lt ha) hi.self_of_nhdsSet

private theorem height_near {u : ℝ} (hu : 0 < u) (ha : a < u) :
    {w : ℂ | 0 < w.im ∧ a < (w.im⁻¹)^2} ∈ 𝓝 (Complex.I / Real.sqrt u) := by
  have ht := Complex.continuous_im.tendsto (Complex.I / Real.sqrt u)
  have hp : 0 < (Complex.I / Real.sqrt u).im := by
    rw [Complex.div_ofReal_im, Complex.I_im]
    exact div_pos zero_lt_one (Real.sqrt_pos.mpr hu)
  have hl := (ht.inv₀ hp.ne').pow 2
  rw [Complex.div_ofReal_im, Complex.I_im, one_div, inv_inv, Real.sq_sqrt hu.le] at hl
  exact (ht.eventually_const_lt hp).and (hl.eventually_const_lt ha)

theorem eventually_lt_leading (ht : TendstoLocallyUniformly F f L)
    (hF : ∀ᶠ i in L, Differentiable ℂ (F i)) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hax : ∀ᶠ i in L, ∀ w, F i w = 0 → w.re = 0) (ha : a < leading f) :
    ∀ᶠ i in L, a < leading (F i) := by
  rcases lt_or_ge a 0 with hn | hn
  · exact Eventually.of_forall fun i => hn.trans_le (leading_nonneg (F i))
  obtain ⟨u,hu,hz⟩ := exists_zero_of_lt_leading hn ha
  have he := Hurwitz.near ht hF hf h0 hz (height_near (hn.trans_lt hu) hu)
  have hlim : Tendsto (fun i => F i 0) L (𝓝 (f 0)) :=
    (tendstoLocallyUniformlyOn_univ.mpr ht).tendsto_at (Set.mem_univ _)
  filter_upwards [hF, hax, he, hlim.eventually_ne h0] with i hi haxis hzero hnz
  obtain ⟨w,hw,hwz⟩ := hzero
  exact hw.2.trans_le (inv_sq_le_leading hi.continuous.continuousAt hnz (haxis w hwz) hw.1 hwz)

theorem leading_tendsto [L.NeBot] (ht : TendstoLocallyUniformly F f L)
    (hF : ∀ᶠ i in L, Differentiable ℂ (F i)) (hf : Differentiable ℂ f) (h0 : f 0 ≠ 0)
    (hax : ∀ᶠ i in L, ∀ w, F i w = 0 → w.re = 0) :
    Tendsto (fun i => leading (F i)) L (𝓝 (leading f)) := by
  refine tendsto_order.mpr ⟨fun _ ha => eventually_lt_leading ht hF hf h0 hax ha, ?_⟩
  intro c hc
  obtain ⟨a,ha,hac⟩ := exists_between hc
  exact (leading_eventually_le ht hf.continuous h0 ha).mono fun _ hi => hi.trans_lt hac

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
