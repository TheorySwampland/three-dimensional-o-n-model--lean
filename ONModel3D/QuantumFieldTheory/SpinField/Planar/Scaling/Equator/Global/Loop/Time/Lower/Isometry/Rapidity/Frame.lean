module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-! Uniform geometric margins for the two complex rapidity coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity

open Filter
open scoped Topology

def cosine (z : ℂ) : ℂ := Complex.cosh z

def sine (z : ℂ) : ℂ := -Complex.I * Complex.sinh z

@[simp] theorem cosine_zero : cosine 0 = 1 := by simp [cosine]

@[simp] theorem sine_zero : sine 0 = 0 := by simp [sine]

theorem coordinates (z : ℂ) :
    (cosine z).re = Real.cosh z.re * Real.cos z.im ∧
    (sine z).re = Real.cosh z.re * Real.sin z.im ∧
    (cosine z).im = Real.sinh z.re * Real.sin z.im ∧
    (sine z).im = -(Real.sinh z.re * Real.cos z.im) := by
  have hc : cosine z =
      (Real.cosh z.re:ℂ) * (Real.cos z.im:ℂ) +
        (Real.sinh z.re:ℂ) * ((Real.sin z.im:ℂ) * Complex.I) := calc
    _ = Complex.cosh ((z.re:ℂ)+(z.im:ℂ)*Complex.I) :=
      congrArg Complex.cosh (Complex.re_add_im z).symm
    _ = _ := by rw [Complex.cosh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
      Complex.ofReal_cosh,Complex.ofReal_sinh,Complex.ofReal_cos,Complex.ofReal_sin]
  have hs : Complex.sinh z =
      (Real.sinh z.re:ℂ) * (Real.cos z.im:ℂ) +
        (Real.cosh z.re:ℂ) * ((Real.sin z.im:ℂ) * Complex.I) := calc
    _ = Complex.sinh ((z.re:ℂ)+(z.im:ℂ)*Complex.I) :=
      congrArg Complex.sinh (Complex.re_add_im z).symm
    _ = _ := by rw [Complex.sinh_add,Complex.cosh_mul_I,Complex.sinh_mul_I,
      Complex.ofReal_cosh,Complex.ofReal_sinh,Complex.ofReal_cos,Complex.ofReal_sin]
  simp [sine,hc,hs,Complex.mul_re,Complex.mul_im,
    Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.sinh_ofReal_re]

theorem near {ε : ℝ} (he : 0 < ε) (he' : ε < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ z : ℂ, ‖z‖ ≤ r →
      |(sine z).re| < (cosine z).re ∧
        ∀ s : ℝ, 1 ≤ s → s ≤ 1+ε/4 →
          (1-ε)*s ≤ (cosine z).re - s*|(sine z).im| := by
  have hc : Continuous fun z => (cosine z).re := by unfold cosine; fun_prop
  have hs : Continuous sine := by unfold sine; fun_prop
  have hr : Continuous fun z => |(sine z).re| := by fun_prop
  have hi : Continuous fun z => |(sine z).im| := by fun_prop
  have hε : 0 < ε/8 := by positivity
  have hc' : ∀ᶠ z in 𝓝 (0:ℂ), 1-ε/8 < (cosine z).re :=
    continuousAt_const.eventually_lt hc.continuousAt (by simp; linarith only [hε])
  have hr' : ∀ᶠ z in 𝓝 (0:ℂ), |(sine z).re| < ε/8 :=
    hr.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  have hi' : ∀ᶠ z in 𝓝 (0:ℂ), |(sine z).im| < ε/8 :=
    hi.continuousAt.eventually_lt continuousAt_const (by simpa using hε)
  obtain ⟨δ,hδ,hnb⟩ := Metric.mem_nhds_iff.mp ((hc'.and hr').and hi')
  refine ⟨min (δ/2) (1/2),lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro z hz
  have hm : z ∈ Metric.ball (0:ℂ) δ := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hz.trans (min_le_left _ _)).trans_lt (by linarith only [hδ])
  obtain ⟨⟨hcr,hsr⟩,hsi⟩ := hnb hm
  refine ⟨by linarith only [hcr,hsr,he'],?_⟩
  intro s hs₁ hs₂
  have hs₀ : 0 ≤ s := zero_le_one.trans hs₁
  have hs' : s ≤ 2 := by linarith only [hs₂,he']
  have hm := (mul_le_mul_of_nonneg_left hsi.le hs₀).trans
    (mul_le_mul_of_nonneg_right hs' hε.le)
  have ht := mul_le_mul_of_nonneg_left hs₂ (sub_nonneg.mpr he'.le)
  nlinarith only [hm,ht,hcr,he,sq_nonneg ε]

private theorem hyperbolic_margin {L s x : ℝ} (hx : |x| ≤ L)
    (hs : s ≤ 1+Real.exp (-L)/(2*Real.exp L)) :
    s*|Real.sinh x| < Real.cosh x := by
  let σ := Real.exp (-L)/(2*Real.exp L)
  have hσ : 0 ≤ σ := by dsimp [σ]; positivity
  have hσe : σ*Real.exp L = Real.exp (-L)/2 := by dsimp [σ]; field_simp
  have hb : |Real.sinh x| ≤ Real.exp L := by
    rw [Real.abs_sinh,Real.sinh_eq]
    linarith only [Real.exp_le_exp.mpr hx,Real.exp_pos (-|x|),Real.exp_pos L]
  have hmargin : Real.exp (-L) ≤ Real.cosh x - |Real.sinh x| := calc
    _ ≤ Real.exp (-|x|) := Real.exp_le_exp.mpr (neg_le_neg hx)
    _ = _ := by rw [Real.abs_sinh,← Real.cosh_abs x,Real.cosh_sub_sinh]
  calc
    _ ≤ (1+σ)*|Real.sinh x| := mul_le_mul_of_nonneg_right hs (abs_nonneg _)
    _ = |Real.sinh x|+σ*|Real.sinh x| := by ring
    _ ≤ |Real.sinh x|+σ*Real.exp L := add_le_add_right (mul_le_mul_of_nonneg_left hb hσ) _
    _ < _ := by rw [hσe]; linarith only [hmargin,Real.exp_pos (-L)]

theorem frame {L : ℝ} (_hL : 1 < L) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ s : ℝ, 1 ≤ s → s ≤ 1+σ → ∀ z : ℂ, ‖z‖ ≤ L →
      (1/2 ≤ |(cosine z).re| ∨ 1/2 ≤ |(sine z).re|) ∧
      (1/4 ≤ |(cosine z).re| → s*|(sine z).im| < |(cosine z).re|) ∧
      (1/4 ≤ |(sine z).re| → s*|(cosine z).im| < |(sine z).re|) := by
  refine ⟨Real.exp (-L)/(2*Real.exp L),by positivity,?_⟩
  intro s _ hs z hz
  obtain ⟨hc,hsr,hci,hsi⟩ := coordinates z
  have hC := Real.one_le_cosh z.re
  have hh := hyperbolic_margin ((Complex.abs_re_le_norm z).trans hz) hs
  simp only [hc,hsr,hci,hsi,abs_neg,abs_mul,abs_of_nonneg (Real.cosh_pos z.re).le]
  refine ⟨?_,?_,?_⟩
  · have htrig : 1/2 ≤ |Real.cos z.im| ∨ 1/2 ≤ |Real.sin z.im| := by
      by_contra! h
      have hc₂ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr h.1
      have hs₂ := (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mpr h.2
      rw [sq_abs] at hc₂ hs₂
      linarith only [Real.cos_sq_add_sin_sq z.im,hc₂,hs₂]
    exact htrig.imp
      (fun h => h.trans (le_mul_of_one_le_left (abs_nonneg _) hC))
      (fun h => h.trans (le_mul_of_one_le_left (abs_nonneg _) hC))
  · intro h
    have hp : 0 < |Real.cos z.im| := by
      by_contra! hn
      rw [le_antisymm hn (abs_nonneg _),mul_zero] at h
      norm_num at h
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hh hp
  · intro h
    have hp : 0 < |Real.sin z.im| := by
      by_contra! hn
      rw [le_antisymm hn (abs_nonneg _),mul_zero] at h
      norm_num at h
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right hh hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower.Sharp.Rapidity
end
