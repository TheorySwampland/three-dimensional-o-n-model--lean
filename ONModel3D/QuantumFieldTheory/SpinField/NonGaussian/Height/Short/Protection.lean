module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short.Forward

/-! The entire forward neighborhood is forbidden on a successful
strict prefix. The signed coordinate is chosen before the current
wave is read. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short

open Wave Budget Experiment

variable {b y : Site} {u v : ℕ} {e : Axis}

theorem ahead.slope (hy : ahead e v b y) (h : u ≤ v)
    {D : Normal.Form} (hd : ‖D‖/2 ≤ D e.unit) :
    3/8 * (2:ℝ)^v * ‖D‖ ≤ D (point y - center u b) := by
  have h₀ := Inside.norm_sub hy
  rw [Axis.point_shift] at h₀
  have hx := child_near h b
  have h₁ := D.le_opNorm (point y - (center v b + point (e.shift v)))
  have h₂ := D.le_opNorm (center u b-center v b)
  rw [Real.norm_eq_abs,map_sub,map_add,Axis.point_shift,map_smul,smul_eq_mul] at h₁
  rw [Real.norm_eq_abs,map_sub] at h₂
  rw [map_sub]
  have hp : 0 < (2:ℝ)^v := by positivity
  linarith only [(abs_le.mp h₁).1,(abs_le.mp h₂).2,
    mul_le_mul_of_nonneg_left hd hp.le,mul_le_mul_of_nonneg_left hx (norm_nonneg D),
    mul_le_mul_of_nonneg_left h₀ (norm_nonneg D)]

theorem ahead.height (hy : ahead e v b y) (h : u ≤ v) {D : Normal.Form}
    (hd : ‖D‖/2 ≤ D e.unit) {F : Space → ℝ} (hf : Differentiable ℝ F)
    (hg : ∀ z, ‖z-center v b‖ ≤ 31*(2:ℝ)^v → ‖fderiv ℝ F z - D‖ ≤ 1/100 * ‖D‖) :
    F (center u b) + 1/5 * (2:ℝ)^v * ‖D‖ ≤ F (point y) := by
  have h₀ := hy.slope h hd
  have hx := child_near h b
  have h₁ := hy.parent.norm_sub
  have hd' : ‖point y-center u b‖ ≤ 17*(2:ℝ)^v := by
    rw [norm_sub_rev] at hx
    linarith only [hx,h₁,norm_sub_le_norm_sub_add_norm_sub (point y) (center v b) (center u b)]
  have hl := (convex_closedBall (center v b) (31*(2:ℝ)^v)).norm_image_sub_le_of_norm_fderiv_le
    (f := F - ⇑D) (C := 1/100 * ‖D‖)
    (fun z _ => (hf z).sub D.differentiableAt) (by
      intro z hz
      rw [fderiv_sub (hf z) D.differentiableAt,D.fderiv]
      exact hg z (by rwa [Metric.mem_closedBall,dist_eq_norm] at hz))
    (x := center u b) (y := point y)
    (by rw [Metric.mem_closedBall,dist_eq_norm]; linarith only [hx,norm_nonneg (center u b-center v b)])
    (by rw [Metric.mem_closedBall,dist_eq_norm]; linarith only [h₁,norm_nonneg (point y-center v b)])
  rw [Real.norm_eq_abs,Pi.sub_apply,Pi.sub_apply] at hl
  rw [map_sub] at h₀
  linarith only [(abs_le.mp hl).1,h₀,mul_le_mul_of_nonneg_left hd' (norm_nonneg D),
    mul_nonneg (norm_nonneg D) (show 0 ≤ (2:ℝ)^v by positivity)]

variable {I : Type} {loc : I → Site} {s : Segment} {w : List I} {x : I}
    {X : ℕ → ℝ} {δ η A K : ℝ} {k₀ k J N : ℕ} {L M : List Segment}

theorem choose_forward (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/1000000)
    (hA : A*(2:ℝ)^s.u ≤ (2:ℝ)^s.v/8) (ω : Experiment.Table) (loc : I → Site) (x : I) :
    ∃ e : Axis, ∀ i, tile s.v (loc i) = tile s.v (loc x) →
      ∀ c j, ahead e s.v (loc x) (loc j) →
        ¬good loc A δ k₀ k (L ++ s::M) s ω i c j := by
  let z := center s.v (loc x)
  let D := fderiv ℝ (height ω δ k₀ k L) z
  have hh : δ + 1/(k₀:ℝ)^2 ≤ 1/10000 := hsm.trans (by norm_num)
  have hp : 0 < ‖D‖ := (before hL hk₀ hk hδ (by linarith only [hh]) ω).pos z
  obtain ⟨e,he⟩ := select_axis D
  refine ⟨e,fun i ht c j hy h => ?_⟩
  have hy' : ahead e s.v (loc i) (loc j) := by
    rw [ahead,center_congr ht]; exact hy
  have h₀ := h hy'.parent
  let ω' := Function.update ω s.v c
  let F := partialHeight ω' δ k₀ k L s (layers k s)
  have hold := height_update hL hk₀ ω le_rfl c δ
  change height ω' δ k₀ k L = _ at hold
  have h₁ : F (point (loc j)) ≤ F (center s.u (loc i)) + A*(2:ℝ)^s.u * ‖D‖ := by
    change value δ k₀ k (L ++ s::M) s ω' _ ≤ value δ k₀ k (L ++ s::M) s ω' _ +
      A * (2:ℝ)^s.u * slope δ k₀ k (L ++ s::M) s ω' (center s.v (loc i)) at h₀
    rw [value,Experiment.slope,past_eq hL hk₀ hk,hold,center_congr ht] at h₀
    unfold F
    rw [partial_end]
    exact h₀
  have hv := ((hL.valid s (by simp)).lt hk₀ hk).le
  have hg (y : Space) (h : ‖y-center s.v (loc i)‖ ≤ 31*(2:ℝ)^s.v) :
      ‖fderiv ℝ F y - D‖ ≤ 1/100 * ‖D‖ := by
    rw [center_congr ht] at h
    have hb := partial_gradient hL hk₀ hk hδ hh (le_refl (layers k s)) ω' h
    rw [hold] at hb
    have hu := (error_bounds hδ hk (le_refl (layers k s)) J k₀).2.trans hsm
    exact hb.trans (mul_le_mul_of_nonneg_right (by linarith only [hu]) (norm_nonneg _))
  have h₂ := hy'.height hv he (partial_diff ω' δ k₀ k L s (layers k s)) hg
  change F _ + _ ≤ F _ at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hA hp.le,
    mul_pos (show 0 < (2:ℝ)^s.v by positivity) hp]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Short
end
