module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Run

/-! Local comparisons in the old gradient unit for any schedule
whose occupied levels fit. This includes long blocks and short
blocks of arbitrary length sharing one chosen wave amplitude. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Run

open NonGaussian Budget Height Height.Wave

variable {δ : ℝ} {k₀ k N n : ℕ} {s : Segment}
    {L M : List Segment} {F : Space → ℝ} {x z : Space}

theorem partial_gradient (hL : Run k N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : ℕ → Coeff) (hx : ‖x-z‖ ≤ 31 * (2:ℝ)^s.v) :
    ‖fderiv ℝ (partialLevel F ω δ k₀ k L s n) x - fderiv ℝ (level F ω δ k₀ k L) z‖ ≤
      3100 * (δ+1/(k₀:ℝ)^2) * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ := by
  have h := hL.before hF hδ hsm hk ω
  obtain ⟨ha,hb⟩ := error_bounds hδ hk hn 0 k₀
  have ht := amplitude_nonneg hδ k₀ k s
  have he : 0 ≤ δ+1/(k₀:ℝ)^2 := by positivity
  refine (h.local_gradient ω (by positivity) ht
    (by linarith only [ha,hb,hsm] : 12 * amplitude δ k₀ k s * n ≤ 1/2) hx).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  change 64 * (48 * (δ+1/(k₀:ℝ)^2)) + _ ≤ _
  linarith only [ha,hb,he]

theorem partial_lipschitz (hL : Run k N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : ℕ → Coeff) {y : Space}
    (hx : ‖x-z‖ ≤ 31 * (2:ℝ)^s.v) (hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v) :
    |partialLevel F ω δ k₀ k L s n x - partialLevel F ω δ k₀ k L s n y| ≤
      2 * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ * ‖x-y‖ := by
  have hbound (u) (hu : u ∈ Metric.closedBall z (31 * (2:ℝ)^s.v)) :
      ‖fderiv ℝ (partialLevel F ω δ k₀ k L s n) u‖ ≤
        2 * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hu
    have ht := partial_gradient hL hF hk hδ hsm hn ω hu
    have he := ht.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hsm] : 3100 * (δ+1/(k₀:ℝ)^2) ≤ 1) (norm_nonneg _))
    linarith only [he,norm_sub_norm_le (fderiv ℝ (partialLevel F ω δ k₀ k L s n) u)
      (fderiv ℝ (level F ω δ k₀ k L) z)]
  rw [← Real.norm_eq_abs]
  exact (convex_closedBall z _).norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => ((hF.diff.comp (differentiable_compose ω δ k₀ k L)).comp
      (differentiable_block ω (amplitude δ k₀ k s) s.v n)) u) hbound
    (by rwa [Metric.mem_closedBall,dist_eq_norm]) (by rwa [Metric.mem_closedBall,dist_eq_norm])

theorem remainder (hL : Run k N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) (hx : ‖x-z‖ ≤ 16 * (2:ℝ)^s.v) :
    |level F ω δ k₀ k (L ++ s::M) x - level F ω δ k₀ k (L ++ [s]) x| ≤
      48 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^s.u * ‖fderiv ℝ (level F ω δ k₀ k L) z‖ := by
  have hh := hL.sublist (List.sublist_append_right L (s::M))
  have hu := hh.lt hk List.mem_cons_self
  let y := compose ω δ k₀ k M x
  have hd : ‖y-x‖ ≤ 24 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^s.u :=
    hh.tail.move ω hδ k₀ hk x
  have hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v := by
    have := mul_le_mul_of_nonneg_right hsm (show 0 ≤ (2:ℝ)^s.u by positivity)
    linarith only [this,hd,hx,Height.dyadic_le hu.le,norm_sub_le_norm_sub_add_norm_sub y x z,
      norm_nonneg (x-z)]
  have ht := partial_lipschitz hL hF hk hδ hsm (le_refl (layers k s)) ω hy
    (by linarith only [hx,norm_nonneg (x-z)] : ‖x-z‖ ≤ 31*(2:ℝ)^s.v)
  rw [partial_end] at ht
  rw [show L ++ s::M = (L ++ [s]) ++ M by simp,level_append]
  exact ht.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))

theorem read (hL : Run k N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) {i : Site} (hx : ‖x - point i‖ ≤ 2 * (2:ℝ)^s.u) :
    value F δ k₀ k (L ++ s::M) s ω x ≤ value F δ k₀ k (L ++ s::M) s ω (center s.u i) +
      6*(2:ℝ)^s.u * slope F δ k₀ k (L ++ s::M) s ω (center s.v i) := by
  have hv := dyadic_le (hL.lt hk (by simp : s ∈ L ++ s::M)).le
  have h₁ := center_near s.u i
  have h₂ := center_near s.v i
  have h₃ : ‖x-center s.u i‖ ≤ 3*(2:ℝ)^s.u := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub x (point i) (center s.u i),hx,h₁]
  have h₄ : ‖x-center s.v i‖ ≤ 31*(2:ℝ)^s.v := by
    linarith only [norm_sub_le_norm_sub_add_norm_sub x (point i) (center s.v i),hx,h₂,hv,
      norm_nonneg (point i-center s.v i)]
  have h₅ : ‖center s.u i-center s.v i‖ ≤ 31*(2:ℝ)^s.v := by
    rw [norm_sub_rev] at h₁
    linarith only [norm_sub_le_norm_sub_add_norm_sub (center s.u i) (point i) (center s.v i),
      h₁,h₂,hv,norm_nonneg (point i-center s.v i)]
  have ht := hL.partial_lipschitz hF hk hδ hsm (le_refl (layers k s)) ω h₄ h₅
  rw [partial_end] at ht
  unfold value slope
  rw [hL.past_eq hk]
  rw [add_comm,← sub_le_iff_le_add]
  exact ((le_abs_self _).trans ht).trans
    ((mul_le_mul_of_nonneg_left h₃ (by positivity)).trans_eq (by ring))

theorem accurate (hL : Run k N L)
    (hF : Variation F N (48*δ)) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) {i : Site} (hs : s ∈ L) {A : ℝ} (hA : 7 ≤ A) :
    ∃ E D : ℝ,
      (∀ x, ‖x-center s.v i‖ ≤ 16*(2:ℝ)^s.v →
        |level F ω δ k₀ k L x - value F δ k₀ k L s ω x| ≤ E) ∧
      (∀ y, ‖y-point i‖ ≤ 2*(2:ℝ)^s.u →
        value F δ k₀ k L s ω y ≤ value F δ k₀ k L s ω (center s.u i) + D) ∧
      2*E+D ≤ A*(2:ℝ)^s.u * slope F δ k₀ k L s ω (center s.v i) := by
  obtain ⟨P,T,rfl⟩ := List.mem_iff_append.mp hs
  let d := slope F δ k₀ k (P ++ s::T) s ω (center s.v i)
  refine ⟨48 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^s.u * d,6 * (2:ℝ)^s.u * d,
    fun x hx => ?_,fun y hy => hL.read hF hk hδ hsm ω hy,?_⟩
  · unfold value d slope
    rw [hL.past_eq hk]
    exact hL.remainder hF hk hδ hsm ω hx
  have hd : 0 ≤ d := norm_nonneg _
  have h := mul_le_mul_of_nonneg_right
    (show 2*48 * (δ + 1/(k₀:ℝ)^2) + 6 ≤ A by linarith only [hsm,hA])
    (show 0 ≤ (2:ℝ)^s.u * d by positivity)
  change _ ≤ A*(2:ℝ)^s.u*d
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Run
