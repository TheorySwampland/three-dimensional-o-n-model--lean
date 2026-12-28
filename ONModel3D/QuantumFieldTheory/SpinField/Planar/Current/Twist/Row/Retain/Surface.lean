module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface.Event
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Height.Experiment.Prior

/-! Refreshing a coefficient preserves all previous height decisions.
The previous gradient also bounds the new one from below in the local
observation cube, with no linearity assumption on the initial height. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface

open NonGaussian Budget Height
open Height.Wave hiding Table
open Height.Experiment (Table past_eq old_order)
open scoped ENNReal

variable {X : ℕ → ℝ} {η K A δ r : ℝ} {k₀ k J N n : ℕ} {s : Segment}
    {L M : List Segment} {I : Type} {loc : I → Site} {b : I} {w : List I}

theorem prior_update (F : Space → ℝ) (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hk₀ : 0 < k₀) (hk : 0 < k) (hn : n ≤ s.v)
    (ω : Table) (c : Coeff) :
    let E := events F loc K A δ k₀ k (L ++ s::M)
    Height.weight r L E b w (Function.update ω n c) = Height.weight r L E b w ω := by
  refine weight_congr fun t ht => ?_
  obtain ⟨P,Q,he⟩ := List.mem_iff_append.mp ht
  have hp : Admissible X η k₀ k J N (P ++ t :: (Q ++ s::M)) := by
    simpa only [he,List.append_assoc,List.cons_append] using hL
  have ho : ∀ u ∈ L, ∀ i, u.u < i → i ≤ u.v → Function.update ω n c i = ω i := by
    intro u hu i hi _
    have h := (old_order hL hk₀ hk u hu).1
    exact Function.update_of_ne (by omega) _ _
  have hpre : P.Sublist L := by rw [he]; exact List.sublist_append_left _ _
  have hend : (P ++ [t]).Sublist L := by
    rw [he,show P ++ t::Q = (P ++ [t]) ++ Q by simp]
    exact List.sublist_append_left _ _
  have hw (R : List Segment) (hr : R.Sublist L) :
      level F (Function.update ω n c) δ k₀ k R = level F ω δ k₀ k R :=
    level_congr (hL.sublist (hr.trans (List.sublist_append_left _ _))) hk₀
      (fun u hu => ho u (hr.subset hu)) δ F
  simp only [events,test,Set.mem_ofPred_eq,value,slope,he,List.append_assoc,List.cons_append,past_eq hp hk₀ hk,
    hw _ hpre,hw _ hend]

theorem old_le_new {F : Space → ℝ} (hL : Admissible X η k₀ k J N (L ++ s::M))
    (hF : Variation F N (48*δ)) (hk₀ : 0 < k₀) (hk : 0 < k) (hδ : 0 ≤ δ) (hsm : δ + 1/(k₀:ℝ)^2 ≤ 1/10000)
    (hn : n ≤ layers k s) (ω : Table) {x z : Space} (hx : ‖x-z‖ ≤ 31*(2:ℝ)^s.v) :
    ‖fderiv ℝ (level F ω δ k₀ k L) z‖ ≤ 2 * ‖fderiv ℝ (partialLevel F ω δ k₀ k L s n) x‖ := by
  have ht := partial_gradient hL hF hk₀ hk hδ hsm hn ω hx
  have hu := (error_bounds hδ hk hn J k₀).2.trans hsm
  have hv := ht.trans (mul_le_mul_of_nonneg_right
    (by linarith : 3100 * error δ k₀ J s ≤ 1/2) (norm_nonneg _))
  rw [norm_sub_rev] at hv
  linarith only [hv,norm_sub_norm_le (fderiv ℝ (level F ω δ k₀ k L) z)
    (fderiv ℝ (partialLevel F ω δ k₀ k L s n) x)]

theorem at_schedule (L : List Segment) {i : ℕ} (hi : i < L.length) :
    L.take i ++ L[i] :: L.drop (i+1) = L := by
  rw [← List.drop_eq_getElem_cons hi,List.take_append_drop]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Surface
