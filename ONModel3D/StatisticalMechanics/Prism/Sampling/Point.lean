module

public import ONModel3D.StatisticalMechanics.Prism.Sampling.Away
public import ONModel3D.StatisticalMechanics.Prism.Sampling.Shrink

/-! A functional supported at the origin and bounded by the Fourier
integral norm is a multiple of evaluation, prism/sampling.md, lines 95–99. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling

open Filter MeasureTheory
open scoped Topology ContDiff

structure AtOrigin (G : (ℝ → ℂ) → ℂ) : Prop where
  add : ∀ {f g : ℝ → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    ContDiff ℝ ∞ g → HasCompactSupport g → G (f + g) = G f + G g
  smul : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    ∀ c : ℂ, G (fun x => c * f x) = c * G f
  bound : ∃ C : ℝ, ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    ‖G f‖ ≤ C * (∫ y : ℝ, ‖laplace f (y * Complex.I)‖)
  away : ∀ {f : ℝ → ℂ}, ContDiff ℝ ∞ f → HasCompactSupport f →
    (tsupport f ⊆ Set.Ioi 0 ∨ tsupport f ⊆ Set.Iio 0) → G f = 0

namespace AtOrigin

variable {G : (ℝ → ℂ) → ℂ} {f g χ : ℝ → ℂ}

private theorem eq_of_sub_zero (h : AtOrigin G) (hf : ContDiff ℝ ∞ f)
    (ht : HasCompactSupport f) (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hz : G (f - g) = 0) : G f = G g := by
  have he := h.add (f := f - g) (hf.sub hg) (ht.sub hs) hg hs
  rwa [sub_add_cancel, hz, zero_add] at he

private theorem zero_near (h : AtOrigin G) (hf : ContDiff ℝ ∞ f)
    (ht : HasCompactSupport f) (hz : f =ᶠ[𝓝 0] 0) : G f = 0 := by
  obtain ⟨u, v, rfl, hu, hsu, hv, hsv, htu, htv⟩ := exists_away_split hf ht hz
  rw [h.add hu hsu hv hsv, h.away hu hsu (.inl htu), h.away hv hsv (.inr htv), add_zero]

private theorem zero_at (h : AtOrigin G) (hc : ContDiff ℝ ∞ χ) (hs : HasCompactSupport χ)
    (hz : χ =ᶠ[𝓝 0] 1) (hf : ContDiff ℝ ∞ f) (ht : HasCompactSupport f)
    (h0 : f 0 = 0) : G f = 0 := by
  obtain ⟨C, hb⟩ := h.bound
  have hl := (tendsto_integral_norm_axis_shrink hf h0 hc hs).const_mul C
  rw [mul_zero] at hl
  refine norm_eq_zero.mp (le_antisymm (ge_of_tendsto hl ?_) (norm_nonneg _))
  filter_upwards [self_mem_nhdsWithin] with ε (he : 0 < ε)
  let g (x : ℝ) := f x * χ (x / ε)
  have hg : ContDiff ℝ ∞ g := hf.mul (hc.comp (contDiff_id.div_const ε))
  have hsg : HasCompactSupport g := ht.mul_right
  -- The two tests agree near the origin, so their difference splits across the two half-axes.
  have heq : G f = G g := by
    apply h.eq_of_sub_zero hf ht hg hsg
    apply h.zero_near (hf.sub hg) (ht.sub hsg)
    have hu : Tendsto (fun x : ℝ => x / ε) (𝓝 0) (𝓝 0) := by
      simpa only [id_eq, zero_div] using (continuous_id.div_const ε).tendsto (0 : ℝ)
    filter_upwards [hu.eventually hz] with x hx
    change χ (x / ε) = 1 at hx
    simp [g, hx]
  rw [heq]
  exact hb hg hsg

theorem apply (h : AtOrigin G) {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hs : HasCompactSupport χ) (hz : χ =ᶠ[𝓝 0] 1) {f : ℝ → ℂ}
    (hf : ContDiff ℝ ∞ f) (ht : HasCompactSupport f) : G f = G χ * f 0 := by
  let g (x : ℝ) := f 0 * χ x
  have hg : ContDiff ℝ ∞ g := contDiff_const.mul hc
  have hsg : HasCompactSupport g := hs.mul_left
  have h0 : (f - g) 0 = 0 := by
    have he : χ 0 = 1 := hz.eq_of_nhds
    simp [g, he]
  have hz' := h.zero_at hc hs hz (f := f - g) (hf.sub hg) (ht.sub hsg) h0
  exact (h.eq_of_sub_zero hf ht hg hsg hz').trans ((h.smul hc hs (f 0)).trans (mul_comm _ _))

end AtOrigin

end QFTModel.ONModel3D.StatisticalMechanics.Prism.Sampling
