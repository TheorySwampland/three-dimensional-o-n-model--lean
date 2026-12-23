module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Good
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! The mean loss of one leg to a complete bridge. The product inequality compares two pairs of legs with their two joint readings, and following one leg resolves each joint reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Sector StatisticalMechanics.PhaseDiagram XY
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {q : I → ℝ}

/-- The remaining leg after a bridge. -/
theorem integrable_leg (hq : 0 ≤ q) (a b x y : I) :
    Integrable (fun t => response g (t 0) x y) (Marked.law g q a b) := by
  have := Marked.law_finite g a b hq
  refine Integrable.of_bound ((continuous_response g x y).comp (continuous_apply 0)).aestronglyMeasurable
    (response g q x y) ((Marked.law_bound g a b hq).mono fun t ht => ?_)
  rw [Real.norm_of_nonneg (response_nonneg ..)]
  exact response_mono g ht.2 x y

theorem leg_after (hq : 0 ≤ q) (a b x y : I) :
    ∫ t, response g (t 0) x y ∂Marked.law g q a b ≤ response g q a b * response g q x y := by
  have := Marked.law_finite g a b hq
  refine (integral_mono_ae (integrable_leg g hq a b x y) (integrable_const (response g q x y))
    ((Marked.law_bound g a b hq).mono fun t ht => response_mono g ht.2 x y)).trans_eq ?_
  rw [integral_const,smul_eq_mul,Marked.law_real g a b hq]

/-- A joint reading of two pairs is resolved by following one of its legs. -/
theorem pair_follow (hq : 0 ≤ q) (c a b v : I) :
    residual g q (Pi.single c 1 + Pi.single a 1) (Pi.single b 1 + Pi.single v 1) =
      ∫ t, response g (t 0) c v ∂Marked.law g q a b + ∫ t, response g (t 0) c b ∂Marked.law g q a v := by
  rw [extract g hq]
  simp only [Pi.add_apply,Nat.cast_add,add_mul,Finset.sum_add_distrib]
  have hs (d : I) (G : I → ℝ) : ∑ e, (((Pi.single d 1 : I → ℕ) e : ℕ):ℝ) * G e = G d := by
    rw [Finset.sum_eq_single_of_mem d (Finset.mem_univ d) fun e _ he => by
      rw [Pi.single_eq_of_ne he,Nat.cast_zero,zero_mul],Pi.single_eq_same,Nat.cast_one,one_mul]
  have hl : (Pi.single b 1 + Pi.single v 1 - Pi.single b 1 : I → ℕ) = Pi.single v 1 :=
    funext fun _ => add_tsub_cancel_left _ _
  have hr : (Pi.single b 1 + Pi.single v 1 - Pi.single v 1 : I → ℕ) = Pi.single b 1 :=
    funext fun _ => add_tsub_cancel_right _ _
  rw [hs,hs,hl,hr]
  simp only [residual_single]

/-- The mean loss of a leg to a bridge is at most the two exchanged pairs. -/
theorem loss_pair (hq : 0 ≤ q) (w b x v : I) :
    2 * (response g q w b * response g q x v - ∫ t, response g (t 0) x v ∂Marked.law g q w b) ≤
      response g q w x * response g q b v + response g q w v * response g q b x := by
  have he (a c d e : I) : residual g q (Pi.single c 1 + Pi.single a 1) (Pi.single d 1 + Pi.single e 1) =
      Real.sqrt (q c) * Real.sqrt (q a) * (Real.sqrt (q d) * Real.sqrt (q e)) *
        fourier g.charge (g.weaken q) (evaluation c * evaluation a / (evaluation d * evaluation e)) := by
    simp only [residual_eq,ratePower_add,Current.ratePower_single,Function.comp_apply,pow_one,
      Current.monomial_mul,Current.monomial_single]
  have hg := Current.fourier_product_lower g.charge (g.weaken_nonneg q) (evaluation w / evaluation b)
    (evaluation x / evaluation v)
  rw [Current.fourier_product] at hg
  have h₁ := he w x b v
  have h₂ := he w v b x
  have k₁ : (evaluation w / evaluation b) * (evaluation x / evaluation v) =
      evaluation x * evaluation w / (evaluation b * evaluation v) := by
    rw [div_mul_div_comm,mul_comm (evaluation w)]
  have k₂ : (evaluation w / evaluation b) / (evaluation x / evaluation v) =
      evaluation v * evaluation w / (evaluation b * evaluation x) := by
    rw [div_div_div_eq,mul_comm (evaluation w)]
  rw [k₁,k₂] at hg
  have hs : 0 ≤ Real.sqrt (q w) * Real.sqrt (q b) * (Real.sqrt (q x) * Real.sqrt (q v)) := by positivity
  have hm := mul_le_mul_of_nonneg_left hg hs
  have hr : 2 * (response g q w b * response g q x v) ≤
      residual g q (Pi.single x 1 + Pi.single w 1) (Pi.single b 1 + Pi.single v 1) +
        residual g q (Pi.single v 1 + Pi.single w 1) (Pi.single b 1 + Pi.single x 1) := by
    rw [h₁,h₂,response,response]
    linarith only [hm]
  rw [pair_follow g hq,pair_follow g hq] at hr
  have l₁ := leg_after g hq w v x b
  have l₂ := leg_after g hq w x v b
  have l₃ : ∫ t, response g (t 0) v x ∂Marked.law g q w b = ∫ t, response g (t 0) x v ∂Marked.law g q w b := by
    simp only [response_comm g _ v x]
  rw [response_comm g q x b] at l₁
  rw [response_comm g q v b] at l₂
  linarith only [hr,l₁,l₂,l₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end