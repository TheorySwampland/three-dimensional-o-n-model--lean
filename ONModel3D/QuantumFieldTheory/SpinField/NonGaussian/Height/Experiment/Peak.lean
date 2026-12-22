module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Definition

/-! A maximum of the final height at the true endpoint satisfies every
earlier screen. This argument only uses the pre-arrival positions and
therefore also applies if the path visits the enlarged box repeatedly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open Wave Budget Crossing

variable {X : ℕ → ℝ} {δ η K A : ℝ} {k₀ k J N : ℕ} {s : Segment} {L M : List Segment}
    {I : Type} {loc : I → Site} {x : I} {w : List I}

theorem center_cost (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : Table) (b : Site) :
    height ω δ k₀ k (L ++ [s]) (point b) ≤
      height ω δ k₀ k (L ++ [s]) (center s.u b) +
        2 * (2:ℝ)^s.u * ‖fderiv ℝ (height ω δ k₀ k L) (center s.v b)‖ := by
  have hs := (hL.valid s (by simp)).lt hk₀ hk
  have hx := center_near s.v b
  have hy : ‖center s.u b - center s.v b‖ ≤ 31 * (2:ℝ)^s.v := by
    have hu := center_near s.u b
    rw [norm_sub_rev] at hu
    linarith only [norm_sub_le_norm_sub_add_norm_sub (center s.u b) (point b) (center s.v b),
      hx,hu,dyadic_le hs.le,norm_nonneg (point b - center s.v b)]
  have hh := partial_lipschitz hL hk₀ hk hδ hsm (le_refl (layers k s)) ω
    (by linarith only [hx,norm_nonneg (point b - center s.v b)] :
      ‖point b-center s.v b‖ ≤ 31*(2:ℝ)^s.v) hy
  rw [partial_end] at hh
  rw [add_comm,← sub_le_iff_le_add]
  exact (abs_le.mp hh).2.trans ((mul_le_mul_of_nonneg_left
    (center_near s.u b) (by positivity)).trans_eq (by ring))

theorem peak (hL : Admissible X η k₀ k J N L)
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hK : 1/2 ≤ K) (hA : 3 ≤ A) (ω : Table)
    (hp : Peak (fun j => height ω δ k₀ k L (point (loc j))) x w) :
    ∀ s ∈ L, ω ∈ events loc K A δ k₀ k L s x w := by
  intro t ht
  obtain ⟨P,Q,rfl⟩ := List.mem_iff_append.mp ht
  let z := center t.v (loc x)
  let d := ‖fderiv ℝ (height ω δ k₀ k P) z‖
  have hd : 0 ≤ d := norm_nonneg _
  change screen loc K A t (value δ k₀ k (P ++ t::Q) t ω) (slope δ k₀ k (P ++ t::Q) t ω z) (loc x) w
  rw [value,slope,past_eq hL hk₀ hk]
  refine screen_of_max (e := 48 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^t.u * d)
    hK hp.1 hp.2 ?_ (center_cost hL hk₀ hk hδ hsm ω (loc x)) ?_
  · intro y hy
    apply Wave.tail hL hk₀ hk hδ hsm ω
    exact hy.norm_sub.trans_eq (by ring)
  · change 2 * (48 * _ * _ * d) + 2 * _ * d ≤ _ * _ * d
    linarith only [mul_le_mul_of_nonneg_right hsm
        (show 0 ≤ (2:ℝ)^t.u * d by positivity),
      mul_le_mul_of_nonneg_right hA (show 0 ≤ (2:ℝ)^t.u * d by positivity),
      show 0 ≤ (2:ℝ)^t.u * d by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
