module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Arrival

/-! Child centers in a single parent are separated at the child
length. Any actual arrival step at one of them is still inside
the parent observation window for all the others. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment

open Wave Budget

variable {I : Type} {loc : I → Site} {s : Segment} {w : List I}
    {b b' : Site} {m n : ℕ} {K : ℝ}

theorem center_distance (h : m ≤ n) (b : Site) :
    dist (center m b) (center n b) ≤ 2*(2:ℝ)^n := by
  rw [dist_eq_norm_sub]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (point b) _).trans ?_
  rw [norm_sub_rev (center m b),two_mul]
  exact add_le_add ((center_near m b).trans (dyadic_le h)) (center_near n b)

theorem distinct_centers (h : tile n b ≠ tile n b') :
    (2:ℝ)^n ≤ dist (center n b) (center n b') := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have he : 1 ≤ |(tile n b i:ℝ) - (tile n b' i:ℝ)| := by
    exact_mod_cast (show (1:ℤ) ≤ |tile n b i - tile n b' i| by
      have := abs_pos.mpr (sub_ne_zero.mpr hi)
      omega)
  rw [dist_eq_norm_sub]
  refine le_trans ?_ (abs_coord_le (center n b-center n b') i)
  change (2:ℝ)^n ≤ |((tile n b i:ℝ)+1/2)*2^n - ((tile n b' i:ℝ)+1/2)*2^n|
  rw [← sub_mul,add_sub_add_right_eq_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^n)]
  exact le_mul_of_one_le_left (by positivity) he

theorem in_parent (hv : s.u ≤ s.v) (hK : K*(2:ℝ)^s.u ≤ 2^s.v)
    (hc : tile s.v b = tile s.v b') (h : ∃ j ∈ w, enlarged K s.u b (loc j)) :
    enlarged 8 s.v b' (position loc w (firstStep loc K s w b)) := by
  have ht := entry_hit (P := enlarged K s.u b) h
  apply (enlarged_congr hc).mp
  refine (((inside_cell s.v b).trans (inside_cell s.u b).symm).trans ht).mono ?_
  linarith only [hK,dyadic_le hv,show 0 < (2:ℝ)^s.u by positivity]

variable {X : ℕ → ℝ} {δ η : ℝ} {k₀ k J N : ℕ} {L M : List Segment}

theorem old_le_new (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : Table) {x z : Space} (hx : ‖x-z‖ ≤ 31*(2:ℝ)^s.v) :
    ‖fderiv ℝ (height ω δ k₀ k L) z‖ ≤ 2 * ‖fderiv ℝ (partialHeight ω δ k₀ k L s n) x‖ := by
  have ht := partial_gradient hL hk₀ hk hδ hsm hn ω hx
  have hu := (error_bounds hδ hk hn J k₀).2.trans hsm
  have hv := ht.trans (mul_le_mul_of_nonneg_right
    (by linarith : 3100 * error δ k₀ J s ≤ 1/2) (norm_nonneg _))
  rw [norm_sub_rev] at hv
  linarith only [hv,norm_sub_norm_le (fderiv ℝ (height ω δ k₀ k L) z)
    (fderiv ℝ (partialHeight ω δ k₀ k L s n) x)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment
end
