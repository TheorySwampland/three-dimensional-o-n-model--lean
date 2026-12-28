module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Sign.Fold

/-!
# Entrywise sign of the two-bond correlations at opposite layers

Both incident currents are oriented in the positive time direction.
After folding, each sum of two currents has a single sine factor. The
two factors have opposite signs in the coordinate expansion.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Sign

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open StatisticalMechanics.FixedCenter.Large.Plane
open scoped Topology

variable {B H : Type} {L : ℕ} [NeZero L]

theorem lower (β : ℝ) (a b c : Circle) :
    -β * XY.im (a / b / c) + -β * XY.im (c / (a*b)) =
      2 * β * XY.re (a / c) * XY.im b := by
  simp only [XY.im,XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,
    Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem upper (β : ℝ) (a b c : Circle) :
    -(-β * XY.im (a * b / c) + -β * XY.im (c / (a/b))) =
      2 * β * XY.re (a / c) * XY.im b := by
  simp only [XY.im,XY.re,div_eq_mul_inv,Circle.coe_mul,Circle.coe_inv_eq_conj,
    Complex.mul_im,Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

variable [Fintype B] [Fintype H]

theorem lower_good (hL : 2 ≤ L) {β : ℝ} (hb : 0 ≤ β) (z : B) :
    Good (fun σ => D β (0 : Time L) z (fold L B σ)) := by
  refine (((Good.const (by positivity : 0 ≤ 2*β)).mul
    ((mean_positive 1 z).dot (coordinate (0,z)))).mul
    (phase_positive (left hL).le z).2).congr fun σ => ?_
  simp only [D,current,zero_sub,neg_add_cancel,zero_add]
  rw [fold_neg,fold_fixed _ (show (0:Time L) = -0 from neg_zero.symm),fold_eq]
  exact (lower _ _ _ _).symm

theorem upper_good (hL : 2 ≤ L) {β : ℝ} (hb : 0 ≤ β) (w : B) :
    Good (fun σ => -D β (L : Time L) w (fold L B σ)) := by
  refine (((Good.const (by positivity : 0 ≤ 2*β)).mul
    ((mean_positive ((L:Time L)-1) w).dot (coordinate (L,w)))).mul
    (phase_positive (right hL).le w).2).congr fun σ => ?_
  have hs : (L : Time L) + 1 = -((L : Time L) - 1) := by
    rw [neg_sub,sub_eq_add_neg,← middle,add_comm]
  simp only [D,current,sub_add_cancel]
  rw [hs,fold_neg,fold_fixed _ middle,fold_eq]
  exact (upper _ _ _ _).symm

omit [NeZero L] [Fintype B] in
theorem continuous_D (β : ℝ) (t : Time L) (z : B) :
    Continuous (fun σ => D β t z σ) := by
  have h (t : Time L) : Continuous (fun σ => current β t z σ) :=
    continuous_const.mul (XY.continuous_im.comp
      ((continuous_apply (t,z)).div' (continuous_apply (t+1,z))))
  exact (h _).add (h _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period.Sign

namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open MeasureTheory StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge

theorem pair_nonneg {B H : Type} [Fintype B] [Fintype H] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (u v : H → B) {β : ℝ} (hb : 0 ≤ β) (z w : B) :
    0 ≤ pair u v β (0 : Time L) (L : Time L) z w := by
  let F (σ : SpinTable L B) := -(D β 0 z σ * D β (L : Time L) w σ * weight L u v β σ)
  have hc : Continuous F := (((Sign.continuous_D β 0 z).mul
    (Sign.continuous_D β (L : Time L) w)).mul
      (Twist.continuous_graphWeight (start u) (stop v) (fun _ => β))).neg
  have hp := Sign.fold_preserving (L := L) (B := B)
  have he : (∫ σ, F (Sign.fold L B σ) ∂XY.product _) = ∫ σ, F σ ∂XY.product _ := by
    rw [← integral_map hp.aemeasurable hc.aestronglyMeasurable,hp.map_eq]
  rw [pair,Twist.average,← neg_div]
  refine div_nonneg ?_ (integral_nonneg fun _ => (Real.exp_pos _).le)
  rw [← integral_neg]
  change 0 ≤ ∫ σ, F σ ∂XY.product _
  rw [← he]
  have hh := (((Sign.lower_good hL hb z).mul (Sign.upper_good hL hb w)).mul
    (Sign.weight_good u v hb)).nonneg
  simpa only [F,mul_neg,neg_mul] using hh

theorem K_sum {B H : Type} [Fintype B] [Fintype H] {L : ℕ} [NeZero L]
    (u v : H → B) (β : ℝ) (d : Time L) (a b : B → ℝ) :
    K u v β d a b = ∑ z, ∑ w, a z * b w * pair u v β 0 d z w := by
  let F (z w : B) (σ : SpinTable L B) :=
    (a z * b w) * (D β 0 z σ * D β d w σ * weight L u v β σ)
  have hi (z w : B) : Integrable (F z w) (XY.product _) := by
    have hc : Continuous (F z w) := continuous_const.mul
      (((Sign.continuous_D β 0 z).mul (Sign.continuous_D β d w)).mul
        (Twist.continuous_graphWeight (start u) (stop v) (fun _ => β)))
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have he (σ : SpinTable L B) :
      V β 0 a σ * V β d b σ * weight L u v β σ = ∑ z, ∑ w, F z w σ := by
    rw [V,V,Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum,Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ => ?_
    unfold F
    ring
  rw [K,Twist.average]
  simp only [he]
  rw [integral_finsetSum _ (fun z _ => integrable_finsetSum _ fun w _ => hi z w),
    Finset.sum_div,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [integral_finsetSum _ (fun w _ => hi z w),Finset.sum_div,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [pair,Twist.average]
  unfold F
  rw [integral_const_mul]
  ring

theorem K_abs_le_scaled {B H : Type} [Fintype B] [Fintype H] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (u v : H → B) {β : ℝ} (hb : 0 ≤ β) {a b : B → ℝ} {C : ℝ}
    (hc : 0 ≤ C) (ha : ∀ z, |a z| ≤ C) (hb' : ∀ z, |b z| ≤ C) :
    |K u v β (L : Time L) a b| ≤ C^2 * K u v β (L : Time L) 1 1 := by
  rw [K_sum,K_sum,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun z _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (pair_nonneg hL u v hb z w)]
  simp only [Pi.one_apply,one_mul,sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ha z) (hb' w) (abs_nonneg _) hc)
    (pair_nonneg hL u v hb z w)

theorem K_abs_le {B H : Type} [Fintype B] [Fintype H] {L : ℕ} [NeZero L]
    (hL : 2 ≤ L) (u v : H → B) {β : ℝ} (hb : 0 ≤ β) {a b : B → ℝ}
    (ha : ∀ z, |a z| ≤ 1) (hb' : ∀ z, |b z| ≤ 1) :
    |K u v β (L : Time L) a b| ≤ K u v β (L : Time L) 1 1 := by
  simpa using K_abs_le_scaled hL u v hb zero_le_one ha hb'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
