module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave.Local

/-! On a parent window the unseen finer waves cost only their total
displacement times the old gradient length. The same estimate
compares any two heights within the segment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave

open Budget

variable {X : ℕ → ℝ} {δ η : ℝ} {k₀ k J N i j : ℕ} {s : Segment} {L M : List Segment}
    {x z : Space}

theorem partial_end (ω : ℕ → Coeff) (δ : ℝ) (k₀ k : ℕ)
    (L : List Segment) (s : Segment) :
    partialHeight ω δ k₀ k L s (layers k s) = height ω δ k₀ k (L ++ [s]) :=
  (height_last ω δ k₀ k L s).symm

theorem tail (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) (hx : ‖x-z‖ ≤ 16 * (2:ℝ)^s.v) :
    |height ω δ k₀ k (L ++ s::M) x - height ω δ k₀ k (L ++ [s]) x| ≤
      48 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^s.u * ‖fderiv ℝ (height ω δ k₀ k L) z‖ := by
  have hh := hL.sublist (List.sublist_append_right L (s::M))
  have hu := (hh.valid s List.mem_cons_self).lt hk₀ hk
  let y := compose ω δ k₀ k M x
  have hd : ‖y-x‖ ≤ 24 * (δ + 1/(k₀:ℝ)^2) * (2:ℝ)^s.u :=
    norm_compose_sub_le ω hh.tail hδ hk₀ hk x
  have hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v := by
    have := mul_le_mul_of_nonneg_right hsm (show 0 ≤ (2:ℝ)^s.u by positivity)
    linarith only [this,hd,hx,dyadic_le hu.le,norm_sub_le_norm_sub_add_norm_sub y x z,
      norm_nonneg (x-z)]
  have ht := partial_lipschitz hL hk₀ hk hδ hsm (le_refl (layers k s)) ω hy
    (by linarith only [hx,norm_nonneg (x-z)] : ‖x-z‖ ≤ 31*(2:ℝ)^s.v)
  rw [partial_end] at ht
  rw [show L ++ s::M = (L ++ [s]) ++ M by simp,height_append]
  exact ht.trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))

theorem intermediate (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (ω : ℕ → Coeff) (hi : i ≤ j) (hj : j ≤ layers k s) (hx : ‖x-z‖ ≤ 16*(2:ℝ)^s.v) :
    |partialHeight ω δ k₀ k L s j x - partialHeight ω δ k₀ k L s i x| ≤
      24 * error δ k₀ J s * (2:ℝ)^(s.v-i) * ‖fderiv ℝ (height ω δ k₀ k L) z‖ := by
  let y := block ω (amplitude δ k₀ k s) (s.v-i) (j-i) x
  have ht : j-i ≤ layers k s := by omega
  have hd : ‖y-x‖ ≤ 12 * error δ k₀ J s * (2:ℝ)^(s.v-i) := by
    refine (norm_block_sub_le ω (amplitude_nonneg hδ k₀ k s) _ _ x).trans ?_
    rw [mul_assoc 12]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (error_bounds hδ hk ht J k₀).1 (by norm_num)) (by positivity)
  have hy : ‖y-z‖ ≤ 31 * (2:ℝ)^s.v := by
    have h := mul_le_mul_of_nonneg_right ((error_bounds hδ hk ht J k₀).2.trans hsm)
      (show 0 ≤ (2:ℝ)^(s.v-i) by positivity)
    linarith only [h,hd,hx,dyadic_le (Nat.sub_le s.v i),
      norm_sub_le_norm_sub_add_norm_sub y x z,norm_nonneg (x-z)]
  have he : partialHeight ω δ k₀ k L s j x = partialHeight ω δ k₀ k L s i y := by
    simp only [partialHeight,Function.comp_apply,y,← block_add,Nat.add_sub_of_le hi]
  rw [he]
  refine (partial_lipschitz hL hk₀ hk hδ hsm (hi.trans hj) ω hy ?_).trans
    ((mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq (by ring))
  linarith only [hx,norm_nonneg (x-z)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Wave
end
