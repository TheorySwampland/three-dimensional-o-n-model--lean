module

public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Mass
public import ONModel3D.StatisticalMechanics.Stiffness.Amplitude.Modulus

/-! Local averages at large scales determine the zero-momentum limit of a scale
regular symbol. The direction of a small momentum runs over a compact sphere,
and a profile near its limit reads the symbol at that momentum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude

open Filter MeasureTheory SchwartzMap
open QuantumFieldTheory.SpinField.OrderedPhase
open scoped Topology

variable {F : Momentum → ℂ}

theorem momentum_split {R : Scale} {k t : Momentum} (hk : k ≠ 0)
    (hR : R.val = 2 * Real.pi / size k) :
    (WithLp.toLp 2 ((2 * Real.pi) • t - k) : Space) =
      size k • (WithLp.toLp 2 (R.val • t) - (size k)⁻¹ • WithLp.toLp 2 k) := by
  have hp := (size_pos hk).ne'
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hR]
  field_simp

/-- One ultrafilter of momenta selects one direction. -/
theorem tendsto_of_direction (hi : IntegrableOn F zone) (hr : IsScaleRegular 1 F) {c : ℂ}
    (hc : ∀ φ : 𝓢(Space, ℂ), (∀ᶠ R : Scale in atTop, Fits R φ) → Tendsto
      (fun R : Scale => average R φ fun k => momentumSq k * F k) atTop (𝓝 (c * mass φ)))
    {l : Filter Momentum} (hl : l ≤ 𝓝[≠] 0) {ω : Space} (hω : ‖ω‖ = 1)
    (hd : Tendsto (fun k : Momentum => (size k)⁻¹ • (WithLp.toLp 2 k : Space)) l (𝓝 ω)) :
    Tendsto (fun k => momentumSq k * F k) l (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hm⟩ := exists_modulus hr (show 0 < ε/4 by positivity)
  let r := min 1 (δ/2)
  have hr0 : 0 < r := lt_min one_pos (by positivity)
  obtain ⟨φ, hφ, hs⟩ := exists_profile ω hr0
  have hne : ∀ᶠ k in l, k ≠ 0 := hl self_mem_nhdsWithin
  have hsize : Tendsto size l (𝓝[>] 0) := by
    have hcont : Continuous size := (PiLp.continuous_toLp 2 _).norm
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hne.mono fun k hk => size_pos hk⟩
    have h0 := hcont.tendsto 0
    rw [show size 0 = 0 by simp [size]] at h0
    exact h0.mono_left (hl.trans nhdsWithin_le_nhds)
  let s (k : Momentum) : Scale := if h : k = 0 then ⟨1, one_pos⟩ else
    ⟨2 * Real.pi / size k, by have := size_pos h; exact Set.mem_Ioi.mpr (by positivity)⟩
  have hsv {k : Momentum} (hk : k ≠ 0) : (s k).val = 2 * Real.pi / size k := by simp [s, hk]
  have hst : Tendsto s l atTop := by
    rw [tendsto_Ioi_atTop]
    refine (((tendsto_inv_nhdsGT_zero.comp hsize).const_mul_atTop
      (show 0 < 2 * Real.pi by positivity))).congr' ?_
    filter_upwards [hne] with k hk
    exact (hsv hk).symm
  have hfits := eventually_fits hω (min_le_left _ _) hs
  have hav := Metric.tendsto_nhds.mp ((hc φ hfits).comp hst) (ε/4 * mass φ) (by positivity)
  have hfour := (tendsto_Ioi_atTop.mp hst).eventually (eventually_ge_atTop 4)
  have hdir := (Metric.tendsto_nhds.mp hd) r hr0
  have hsmall := (tendsto_nhdsWithin_iff.mp hsize).1.eventually
    (gt_mem_nhds (show (0:ℝ) < 1/3 by norm_num))
  filter_upwards [hne, hav, hfour, hdir, hsmall] with k hk hk₁ hk₂ hk₃ hk₄
  have hp := size_pos hk
  have hfit : Fits (s k) φ := fits_of_le hω (min_le_left _ _) hs hk₂
  have hloc : ∀ t ∈ cell, dilate (s k) φ t ≠ 0 →
      ‖(fun k => (momentumSq k * F k : ℂ)) ((2 * Real.pi) • t) - momentumSq k * F k‖ ≤ ε/4 := by
    intro t _ ht
    have h₁ := hs _ ht
    have h₂ : size ((2 * Real.pi) • t - k) ≤ (2 * r) * size k := by
      rw [size, momentum_split hk (hsv hk), norm_smul, Real.norm_of_nonneg hp.le, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ hp.le
      have h₃ := norm_sub_le_norm_sub_add_norm_sub (WithLp.toLp 2 ((s k).val • t) : Space) ω
        ((size k)⁻¹ • WithLp.toLp 2 k)
      rw [dist_comm, dist_eq_norm] at hk₃
      linarith
    have hr1 : r ≤ 1 := min_le_left _ _
    have hr2 : 2 * r ≤ δ := by have : r ≤ δ/2 := min_le_right _ _; linarith
    refine hm k _ hk (fun i => (abs_le_size k i).trans (by linarith)) (fun i => ?_)
      (h₂.trans (mul_le_mul_of_nonneg_right hr2 hp.le))
    have := (abs_le_size ((2 * Real.pi) • t) i).trans (size_le_add k _)
    nlinarith
  have hk₅ := norm_average_sub_le (integrableOn_weighted hi) hfit hloc
  rw [Function.comp_apply, dist_eq_norm] at hk₁
  have htri : ‖(momentumSq k * F k : ℂ) * mass φ - c * mass φ‖ ≤ ε/2 * mass φ := by
    have := norm_sub_le_norm_sub_add_norm_sub ((momentumSq k * F k : ℂ) * mass φ)
      (average (s k) φ fun k => momentumSq k * F k) (c * mass φ)
    rw [norm_sub_rev] at hk₅
    linarith
  rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hφ.le] at htri
  rw [dist_eq_norm]
  have := le_of_mul_le_mul_right htri hφ
  linarith

theorem tendsto_of_average (hi : IntegrableOn F zone) (hr : IsScaleRegular 1 F) {c : ℂ}
    (hc : ∀ φ : 𝓢(Space, ℂ), (∀ᶠ R : Scale in atTop, Fits R φ) → Tendsto
      (fun R : Scale => average R φ fun k => momentumSq k * F k) atTop (𝓝 (c * mass φ))) :
    Tendsto (fun k => momentumSq k * F k) (𝓝[≠] 0) (𝓝 c) := by
  rw [tendsto_iff_ultrafilter]
  intro g hg
  let d (k : Momentum) : Space := (size k)⁻¹ • WithLp.toLp 2 k
  have hs : ∀ᶠ k in (g : Filter Momentum), d k ∈ Metric.sphere (0 : Space) 1 := by
    filter_upwards [hg self_mem_nhdsWithin] with k hk
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (size_nonneg k)]
    exact inv_mul_cancel₀ (size_pos hk).ne'
  obtain ⟨ω, hω, hd⟩ := (isCompact_sphere (0 : Space) 1).ultrafilter_le_nhds (g.map d)
    (le_principal_iff.mpr hs)
  exact tendsto_of_direction hi hr hc hg (mem_sphere_zero_iff_norm.mp hω) hd

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Amplitude
end
