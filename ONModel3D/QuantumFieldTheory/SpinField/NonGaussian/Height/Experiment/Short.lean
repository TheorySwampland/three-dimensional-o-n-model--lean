module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Center

/-! On a short segment the only new coefficient table is at its initial
scale. Earlier selected intervals are unchanged, and the old gradient
length in the tolerance can be compared to the fresh differential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open Wave Budget

variable {I : Type} {loc : I → Site} {s : Segment} {w : List I} {b : I}
    {X : ℕ → ℝ} {δ η A K : ℝ} {k₀ k J N : ℕ} {L M : List Segment}

theorem short_value (hL : Admissible X η k₀ k J N (L ++ s::M)) (hk₀ : 0 < k₀) (hk : 0 < k)
    (hs : s.long = false) (δ : ℝ) (ω : Table) (c : Coeff) :
    value δ k₀ k (L ++ s::M) s (Function.update ω s.v c) =
      height ω δ k₀ k L ∘ phi c (1/(k₀:ℝ)^2) (2^s.v) := by
  rw [value,past_eq hL hk₀ hk,height_last,height_update hL hk₀ ω le_rfl]
  funext x
  simp [amplitude,layers,hs,block_succ]

theorem short_gradient (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hs : s.long = false) (ω : Table) (c : Coeff) (b : Site) :
    slope δ k₀ k (L ++ s::M) s (Function.update ω s.v c) (center s.v b) ≤
      2 * ‖fderiv ℝ (height ω δ k₀ k L ∘ phi c (1/(k₀:ℝ)^2) (2^s.v)) (center s.u b)‖ := by
  have hv := (hL.valid s (by simp)).lt hk₀ hk
  have hx := center_distance hv.le b
  rw [dist_eq_norm_sub] at hx
  have h := old_le_new hL hk₀ hk hδ hsm (le_refl (layers k s))
    (Function.update ω s.v c)
    (by linarith only [hx,norm_nonneg (center s.u b - center s.v b)] :
      ‖center s.u b-center s.v b‖ ≤ 31*(2:ℝ)^s.v)
  rw [partial_end] at h
  rw [← short_value hL hk₀ hk hs,slope,value,past_eq hL hk₀ hk]
  exact h

def fresh (loc : I → Site) (K A δ : ℝ) (k₀ k : ℕ) (l : List Segment)
    (s : Segment) (ω : Table) (w : List I) (b : I) : Set Coeff :=
  {c | Function.update ω s.v c ∈ events loc K A δ k₀ k l s b w}

theorem short_pass (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hs : s.long = false) (hA : 0 ≤ A) (hK : K*(2:ℝ)^s.u ≤ 2^s.v)
    {ω : Table} {c : Coeff} (he : c ∈ fresh loc K A δ k₀ k (L ++ s::M) s ω w b)
    {b' : I} (hh : ∃ j ∈ w, enlarged K s.u (loc b') (loc j))
    (hb : tile s.v (loc b') = tile s.v (loc b))
    (ht : firstStep loc K s w (loc b') < firstStep loc K s w (loc b)) :
    let f := height ω δ k₀ k L ∘ phi c (1/(k₀:ℝ)^2) (2^s.v)
    f (point (position loc w (firstStep loc K s w (loc b')))) ≤
      f (center s.u (loc b)) + (2*A)*(2:ℝ)^s.u * ‖fderiv ℝ f (center s.u (loc b))‖ := by
  let ω' := Function.update ω s.v c
  have he' : screen loc K A s (value δ k₀ k (L ++ s::M) s ω')
      (slope δ k₀ k (L ++ s::M) s ω' (center s.v (loc b))) (loc b) w := he
  have hv := ((hL.valid s (by simp)).lt hk₀ hk).le
  have hu := screen_before he' ht (in_parent hv hK hb hh)
  unfold ω' at hu
  rw [short_value hL hk₀ hk hs] at hu
  exact hu.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left
    (short_gradient hL hk₀ hk hδ hsm hs ω c (loc b)) (by positivity)).trans_eq (by ring)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
