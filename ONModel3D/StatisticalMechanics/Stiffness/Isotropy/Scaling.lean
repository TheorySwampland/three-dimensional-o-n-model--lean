module

public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Profile
public import ONModel3D.StatisticalMechanics.Stiffness.Isotropy.Spectral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Scaling limits of functions on the circle with positive Hankel forms. The
lattice dispersion becomes the squared frequency, and the three-point
inequality passes to pointwise limits along any filter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy

open Filter MeasureTheory Set
open scoped Topology

theorem tendsto_sin_scale (y : ℝ) :
    Tendsto (fun t : ℝ => Real.sin (t * y) / t) (𝓝[>] 0) (𝓝 y) := by
  have hd : HasDerivAt (fun t : ℝ => Real.sin (t * y)) y 0 := by
    have := ((hasDerivAt_id (0:ℝ)).mul_const y).sin
    simpa using this
  have := hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  refine this.congr fun t => ?_
  simp [div_eq_inv_mul]

private theorem tendsto_dispersion (y B : ℝ) :
    Tendsto (fun t : ℝ => (Real.cos (t * y) - Real.cos (t * B)) / t^2) (𝓝[>] 0)
      (𝓝 ((B^2 - y^2) / 2)) := by
  have h := (((tendsto_sin_scale (B / 2)).pow 2).sub ((tendsto_sin_scale (y / 2)).pow 2)).const_mul 2
  rw [show 2 * ((B / 2)^2 - (y / 2)^2) = (B^2 - y^2) / 2 by ring] at h
  refine h.congr fun t => ?_
  have hs (z : ℝ) : Real.sin (t * (z / 2))^2 = (1 - Real.cos (t * z)) / 2 := by
    rw [Real.sin_sq_eq_half_sub, show 2 * (t * (z / 2)) = t * z by ring]
    ring
  rw [div_pow, div_pow, hs, hs]
  ring

variable {ι : Type} {U : Filter ι} [U.NeBot] {τ : ι → ℝ} {f : ι → ℝ → ℝ} {g : ℝ → ℝ}

/-- The limit of rescaled spectral functions is a profile. -/
theorem profile_of_limit (hτ : Tendsto τ U (𝓝[>] 0))
    (hf : ∀ᶠ n in U, IntegrableOn (f n) (Icc (-Real.pi) Real.pi) ∧ HankelForm (coefficient (f n)))
    (hc : ∀ ω : ℝ, 0 ≤ ω → ∀ᶠ n in U, ContinuousAt (f n) (τ n * ω) ∧
      ContinuousAt (f n) (-(τ n * ω)) ∧ f n (-(τ n * ω)) = f n (τ n * ω))
    (hg : ∀ ω : ℝ, 0 ≤ ω → Tendsto (fun n => f n (τ n * ω)) U (𝓝 (g ω))) : IsProfile g := by
  have hpos : ∀ᶠ n in U, 0 < τ n := hτ.eventually self_mem_nhdsWithin
  have hsmall (B : ℝ) : ∀ᶠ n in U, τ n * B < Real.pi := by
    have h : Tendsto (fun t : ℝ => t * B) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun t : ℝ => t * B := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (h.comp hτ).eventually (gt_mem_nhds Real.pi_pos)
  have hs {y B : ℝ} (hy : 0 ≤ y) (hyB : y < B) :
      Tendsto (fun n => τ n^2 * cosSlope (f n) (τ n * B) (τ n * y)) U (𝓝 (4 * slope g B y)) := by
    have hB : 0 ≤ B := hy.trans hyB.le
    have hd : (B^2 - y^2) / 2 ≠ 0 := by
      have : y^2 < B^2 := by gcongr
      linarith
    have h := (((hg y hy).sub (hg B hB)).const_mul 2).div ((tendsto_dispersion y B).comp hτ) hd
    rw [show 2 * (g y - g B) / ((B^2 - y^2) / 2) = 4 * slope g B y by
      rw [slope]; field_simp; ring] at h
    refine h.congr' ?_
    filter_upwards [hc y hy, hc B hB, hpos] with n h₁ h₂ h₃
    simp only [Pi.div_apply, Function.comp_apply]
    rw [cosSlope, h₁.2.2, h₂.2.2]
    by_cases hz : Real.cos (τ n * y) - Real.cos (τ n * B) = 0
    · simp [hz]
    · field_simp
      ring
  have hanti {y B : ℝ} (hy : 0 ≤ y) (hyB : y < B) : 0 ≤ slope g B y := by
    have : 0 ≤ 4 * slope g B y := by
      refine ge_of_tendsto (hs hy hyB) ?_
      filter_upwards [hf, hc y hy, hc B (hy.trans hyB.le), hpos, hsmall B] with n h₁ h₂ h₃ h₄ h₅
      refine mul_nonneg (sq_nonneg _) ((cosSlope_three h₁.1 h₁.2
        ⟨mul_nonneg h₄.le (hy.trans hyB.le), h₅⟩ ⟨h₃.1, h₃.2.1⟩).1 _ ⟨mul_nonneg h₄.le hy, ?_⟩
          h₂.1 h₂.2.1)
      exact mul_lt_mul_of_pos_left hyB h₄
    linarith
  refine ⟨fun y B hy hyB => ?_, fun a x c B ha hax hxc hcB => ?_⟩
  · have hd : 0 < B^2 - y^2 := by
      have : y^2 < B^2 := by gcongr
      linarith
    have := mul_nonneg (hanti hy hyB) hd.le
    rw [slope, div_mul_cancel₀ _ hd.ne'] at this
    linarith
  · have hx := ha.trans hax.le
    have hc' := hx.trans hxc.le
    have hB := hc'.trans hcB.le
    have la := hs ha (hax.trans (hxc.trans hcB))
    have lx := hs hx (hxc.trans hcB)
    have lc := hs hc' hcB
    have h := le_of_tendsto_of_tendsto
      (lx.mul ((((tendsto_dispersion x c).comp hτ).mul lc).add
        (((tendsto_dispersion a x).comp hτ).mul la)))
      (((tendsto_dispersion a c).comp hτ).mul (la.mul lc)) ?_
    · unfold ThreePoint
      linear_combination h / 8
    · filter_upwards [hf, hc a ha, hc x hx, hc c hc', hc B hB, hpos, hsmall B]
        with n h₁ ka kx kc kB h₄ h₅
      have hm {u v : ℝ} (huv : u < v) : τ n * u < τ n * v := mul_lt_mul_of_pos_left huv h₄
      have := (cosSlope_three h₁.1 h₁.2 ⟨mul_nonneg h₄.le hB, h₅⟩ ⟨kB.1, kB.2.1⟩).2
        (τ n * a) (τ n * x) (τ n * c) (mul_nonneg h₄.le ha) (hm hax) (hm hxc) (hm hcB) (by
          intro y hy
          rcases hy with rfl | rfl | rfl
          · exact ⟨ka.1, ka.2.1⟩
          · exact ⟨kx.1, kx.2.1⟩
          · exact ⟨kc.1, kc.2.1⟩)
      have := mul_le_mul_of_nonneg_left this (sq_nonneg (τ n))
      simp only [Function.comp_apply]
      have hn := h₄.ne'
      convert this using 1 <;> field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Isotropy
end
