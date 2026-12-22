module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Gradient
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Screen

/-! The gradient estimate at every intermediate sublevel. The small
term inherited from a short wave is suppressed by the clearance J
when the new segment is long. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Budget

def error (δ : ℝ) (k₀ J : ℕ) (s : Segment) :=
  δ + 1/(k₀:ℝ)^2 * (3/4)^(if s.long then J else 0)

def partialHeight (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ)
    (L : List Segment) (s : Segment) (n : ℕ) :=
  height ω δ k₀ k L ∘ block ω (amplitude δ k₀ k s) s.v n

variable {X : ℕ → ℝ} {δ η : ℝ} {k₀ k J N n : ℕ} {s : Segment} {L M : List Segment}
    {x z : Space}

theorem error_bounds (hδ : 0 ≤ δ) (hk : 0 < k) (hn : n ≤ layers k s) (J : ℕ) (k₀ : ℕ) :
    amplitude δ k₀ k s * n ≤ error δ k₀ J s ∧ error δ k₀ J s ≤ δ + 1/(k₀:ℝ)^2 := by
  constructor
  · refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn)
      (amplitude_nonneg hδ k₀ k s)).trans ?_
    rw [amplitude_mul_layers δ k₀ hk s]
    unfold error
    split
    · exact le_add_of_nonneg_right (by positivity)
    · rw [pow_zero,mul_one]
      exact le_add_of_nonneg_left hδ
  · unfold error
    exact add_le_add le_rfl (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (by norm_num) (by norm_num)))

theorem partial_diff (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ)
    (L : List Segment) (s : Segment) (n : ℕ) :
    Differentiable ℝ (partialHeight ω δ k₀ k L s n) :=
  ((EuclideanSpace.proj 0 : Space →L[ℝ] ℝ).differentiable.comp
    (differentiable_compose ω δ k₀ k L)).comp (differentiable_block ω _ _ _)

theorem partial_gradient (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : ℕ → Coeff) (hx : ‖x-z‖ ≤ 31 * (2:ℝ)^s.v) :
    ‖fderiv ℝ (partialHeight ω δ k₀ k L s n) x - fderiv ℝ (height ω δ k₀ k L) z‖ ≤
      3100 * error δ k₀ J s * ‖fderiv ℝ (height ω δ k₀ k L) z‖ := by
  have h := before hL hk₀ hk hδ (by linarith only [hsm]) ω
  obtain ⟨ha,hb⟩ := error_bounds hδ hk hn J k₀
  have ht := amplitude_nonneg hδ k₀ k s
  have he := (mul_nonneg ht (Nat.cast_nonneg (α := ℝ) n)).trans ha
  refine (h.local_gradient ω (cost_nonneg hδ (by positivity) _) ht
    (by linarith only [ha,hb,hsm] : 12 * amplitude δ k₀ k s * n ≤ 1/2) hx).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change 64 * (48 * error δ k₀ J s) + _ ≤ _
  linarith only [ha,he]

theorem partial_lipschitz (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : ℕ → Coeff) {y : Space}
    (hx : ‖x-z‖ ≤ 31 * (2:ℝ)^s.v) (hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v) :
    |partialHeight ω δ k₀ k L s n x - partialHeight ω δ k₀ k L s n y| ≤
      2 * ‖fderiv ℝ (height ω δ k₀ k L) z‖ * ‖x-y‖ := by
  have hbound (u) (hu : u ∈ Metric.closedBall z (31 * (2:ℝ)^s.v)) :
      ‖fderiv ℝ (partialHeight ω δ k₀ k L s n) u‖ ≤
        2 * ‖fderiv ℝ (height ω δ k₀ k L) z‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hu
    have ht := partial_gradient hL hk₀ hk hδ hsm hn ω hu
    have hcost := (error_bounds hδ hk hn J k₀).2.trans hsm
    have he := ht.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hcost] : 3100 * error δ k₀ J s ≤ 1) (norm_nonneg _))
    linarith only [he,norm_sub_norm_le (fderiv ℝ (partialHeight ω δ k₀ k L s n) u)
      (fderiv ℝ (height ω δ k₀ k L) z)]
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall z _).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => partial_diff ω δ k₀ k L s n u) hbound
    (by rwa [Metric.mem_closedBall,dist_eq_norm]) (by rwa [Metric.mem_closedBall,dist_eq_norm])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
