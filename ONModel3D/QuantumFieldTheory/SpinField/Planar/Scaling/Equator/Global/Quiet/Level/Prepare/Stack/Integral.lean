module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Stack.Geometry
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Integrating thin rotated slabs reconstructs a window uniformly as
the thickness tends to zero. All the approximants also vanish outside a
common ball once the thickness is below one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack

open Critical Filter MeasureTheory Real Set
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Rigid.Special.Axis.Margin (slabTime slabTime_shrinks)
open scoped Topology

variable {f : Point 2 → ℝ} {n m : ℕ} {θ δ ε R : ℝ}

/-- The contribution of one rotated slab. -/
def layer (m n : ℕ) (f : Point 2 → ℝ) (θ : ℝ) (x : Point 2) : ℝ :=
  slabTime m (offset θ x) * leaf n f θ (foot θ x)

/-- The full angular integral of the rotated slabs. -/
def blend (m n : ℕ) (f : Point 2 → ℝ) (x : Point 2) : ℝ :=
  ∫ θ in 0..π, layer m n f θ x

theorem layer_continuous (hf : Continuous f) (m n : ℕ) :
    Continuous fun p : ℝ × Point 2 => layer m n f p.1 p.2 := by
  have hc := leafPoint_continuous.comp (continuous_fst.prodMk foot_continuous)
  have hp : Continuous fun p : ℝ × Point 2 => foot p.1 p.2 1 :=
    (show Continuous fun q : Rotation.Plane => q 1 by fun_prop).comp foot_continuous
  exact ((slabTime_continuous m).comp offset_continuous).mul
    ((hp.mul (smoothTransition.continuous.comp (continuous_const.mul hp))).mul (hf.comp hc))

theorem layer_support (hR : ∀ x, f x ≠ 0 → radius x ≤ R)
    (hm : tsupport (slabTime m) ⊆ Metric.ball 0 1) (n : ℕ) (θ : ℝ) (x : Point 2)
    (hx : R+1 < ‖x‖) : layer m n f θ x = 0 := by
  by_contra h
  have h₁ := hR _ (right_ne_zero_of_mul (right_ne_zero_of_mul h))
  have h₂ := hm (subset_tsupport (slabTime m) (left_ne_zero_of_mul h))
  rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h₂
  have h₃ := (Collision.norm_le_radius _).trans h₁
  have h₄ := (norm_le_norm_add_const_of_dist_le (dist_le_offset θ x)).trans
    (add_le_add h₃ le_rfl)
  linarith only [h₂,h₄,hx]

theorem layer_eq (h : ∀ x, f x ≠ 0 → 1 ≤ n * x 0) (m : ℕ) (hθ : θ ∈ Icc 0 π) (x : Point 2) :
    layer m n f θ x = kernel m θ x * f (leafPoint θ (foot θ x)) := by
  let q := foot θ x
  by_cases hy : f (leafPoint θ q) = 0
  · rw [layer,leaf]
    dsimp only [q] at hy
    rw [hy,mul_zero,mul_zero,mul_zero]
  have hh := h _ hy
  rw [leafPoint_zero] at hh
  have hr := pos_of_mul_pos_right (one_pos.trans_le hh) n.cast_nonneg
  have hp := pos_of_mul_pos_right hr (sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)
  have hq : 1 ≤ n * q 1 :=
    hh.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hp.le (sin_le_one θ)) n.cast_nonneg)
  dsimp only [q] at hq
  rw [layer,leaf,smoothTransition.one_of_one_le hq,mul_one,kernel,mul_assoc]

private theorem estimate (hf : Continuous f) (h : ∀ x, f x ≠ 0 → 1 ≤ n * x 0)
    (hd : ∀ x, f x ≠ 0 → 2 * δ ≤ x 0) (hm : tsupport (slabTime m) ⊆ Metric.ball 0 δ)
    (he : 0 < ε) (hu : ∀ x y, dist x y < δ → dist (f x) (f y) < ε) (x : Point 2) :
    |blend m n f x - f x| ≤ ε := by
  rcases le_or_gt δ (x 0) with hx | hx
  · have hk := (kernel_continuous m x).intervalIntegrable (μ := volume) 0 π
    have hl := (layer_continuous hf m n).comp
      (show Continuous (fun θ : ℝ => (θ,x)) from continuous_id.prodMk continuous_const)
    change Continuous (fun θ => layer m n f θ x) at hl
    have h₁ : blend m n f x - f x =
        ∫ θ in 0..π, layer m n f θ x - kernel m θ x * f x := by
      rw [intervalIntegral.integral_sub (hl.intervalIntegrable _ _) (hk.mul_const _),
        intervalIntegral.integral_mul_const,kernel_mass hm hx,one_mul,blend]
    rw [h₁,← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le pi_pos.le ?_ (hk.mul_const ε)).trans_eq ?_
    · refine .of_forall fun θ hθ => ?_
      have ht : θ ∈ Icc 0 π := ⟨hθ.1.le,hθ.2⟩
      rw [layer_eq h m ht,← mul_sub,Real.norm_eq_abs,abs_mul,
        abs_of_nonneg (kernel_nonneg hm hx ht)]
      by_cases hz : slabTime m (offset θ x) = 0
      · simp only [kernel,hz,zero_mul,le_refl]
      have h₂ := hm (subset_tsupport _ hz)
      rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h₂
      have h₃ := hu (leafPoint θ (foot θ x)) x (by rw [dist_comm]; exact (dist_le_offset θ x).trans_lt h₂)
      rw [Real.dist_eq] at h₃
      exact mul_le_mul_of_nonneg_left h₃.le (kernel_nonneg hm hx ht)
    · rw [intervalIntegral.integral_mul_const,kernel_mass hm hx,one_mul]
  · have h₀ : f x = 0 := by
      by_contra h₁
      have h₂ := h _ h₁
      have h₃ := pos_of_mul_pos_right (one_pos.trans_le h₂) n.cast_nonneg
      linarith only [h₃,hx,hd _ h₁]
    have hz : blend m n f x = 0 := by
      have ho : ∀ θ, layer m n f θ x = 0 := by
        intro θ
        by_contra hh
        have h₁ := hd _ (right_ne_zero_of_mul (right_ne_zero_of_mul hh))
        have h₂ := hm (subset_tsupport (slabTime m) (left_ne_zero_of_mul hh))
        rw [Metric.mem_ball,Real.dist_eq,sub_zero] at h₂
        have h₃ := (dist_le_offset θ x).trans_lt h₂
        rw [dist_eq_norm] at h₃
        have h₄ := (norm_le_pi_norm (x - leafPoint θ (foot θ x)) 0).trans_lt h₃
        rw [Pi.sub_apply,Real.norm_eq_abs] at h₄
        linarith only [h₁,hx,(abs_lt.mp h₄).1]
      simp [blend,ho]
    rw [hz,h₀,sub_zero,abs_zero]
    exact he.le

/-- The slab integral approaches the original window uniformly. -/
theorem blend_uniform (hf : Continuous f) (hc : HasCompactSupport f)
    (h : ∀ x, f x ≠ 0 → 1 ≤ n * x 0) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ x, |blend m n f x - f x| ≤ ε := by
  obtain ⟨η,hη,hu⟩ := Metric.uniformContinuous_iff.mp (hc.uniformContinuous_of_continuous hf) ε he
  let δ := min η (1 / ((n:ℝ)+1) / 2)
  have hd : 0 < δ := lt_min hη (by positivity)
  have hb (x : Point 2) (hx : f x ≠ 0) : 2 * δ ≤ x 0 := by
    have h₁ := h _ hx
    have h₂ := pos_of_mul_pos_right (one_pos.trans_le h₁) n.cast_nonneg
    have h₃ : 1 / ((n:ℝ)+1) ≤ x 0 := (div_le_iff₀ (by positivity)).mpr (by nlinarith only [h₁,h₂])
    have h₄ : δ ≤ 1 / ((n:ℝ)+1) / 2 := min_le_right _ _
    linarith only [h₃,h₄]
  filter_upwards [slabTime_shrinks δ hd] with m hm
  exact estimate hf h hb hm he fun _ _ hh => hu (hh.trans_le (min_le_left _ _))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Stack
