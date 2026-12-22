module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Law

/-! Odd products of times at unread sites. The remaining radius
at the incoming endpoint occurs exactly once even for repeated marks. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked

open Filter MeasureTheory Occupation Sector Arm
open StatisticalMechanics.PhaseDiagram XY XY.Current
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q : I → ℝ} {a b : I}

theorem integral_time (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a b x : I) (hx : q x = 1) :
    (∫ h, time x h ∂law g q a b) = pairResponse g q a b x / 2 := by
  rw [law_read g _ _ (time_measurable _) (fun h => (time_bound x h).1),pairResponse,
    div_right_comm]
  congr 1
  rw [← ENNReal.toReal_ofReal (div_nonneg (pairSource_nonneg g h₀ a b x) zero_le_two),
    ← one g h₀ h₁ a b x hx]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [Walk.paths_bound g a b (h := initial q) h₀] with h hh
  rw [time_eq hh.1 (hh.2.trans h₁),ENNReal.ofReal_mul (vacuum_pos _ _).le]

theorem integral_product (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a b : I) (w : List I) :
    (∫ h, (w.map fun x => time x h).prod ∂law g q a b) ≤
      active a (marked g w) (unit b) 0 q / vacuum g q := by
  rw [law_read g _ _ (product_measurable w) (product_nonneg w)]
  have hp : 0 ≤ active a (marked g w) (unit b) 0 q :=
    add_nonneg (marked_nonneg g h₀ h₁ _ _ _) (marked_nonneg g h₀ h₁ _ _ _)
  refine div_le_div_of_nonneg_right ?_ (vacuum_pos _ _).le
  refine le_trans ?_ (ENNReal.toReal_ofReal hp).le
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [← identity_at g h₀ h₁]
  refine lintegral_mono_ae ?_
  filter_upwards [Walk.paths_bound g a b (h := initial q) h₀] with h hh
  have hu := hh.2.trans h₁
  simp only [time_eq hh.1 hu]
  exact ENNReal.ofReal_le_ofReal ((mul_comm _ _).le.trans (marked_lower g hh.1 hu w))

theorem unit_product (w : List I) (hw : ∀ z ∈ w, q z = 1) :
    ratePower (Real.sqrt ∘ q) (counts w) = 1 := by
  induction w with
  | nil => simp [counts,ratePower]
  | cons x w ih =>
    rw [counts,ratePower_add,double,ratePower_add,ih (fun z hz => hw z (List.mem_cons_of_mem _ hz))]
    simp [unit,ratePower_single,hw x List.mem_cons_self]

theorem odd (h₀ : 0 ≤ q) (h₁ : q ≤ 1) (a : I) (hb : q b = 1)
    (w : List I) (hw : Odd w.length) (hu : ∀ z ∈ w, q z = 1)
    {B : ℝ} (hp : 0 ≤ B) (h : ∀ X Y : List I, w.Perm (X++Y) → X.length = Y.length+1 →
      Real.sqrt (q a) * XY.fourier g.charge (g.weaken q)
        ((labels X / labels Y)^2 / (evaluation a * evaluation b)) ≤ B) :
    (∫ u, (w.map fun x => time x u).prod ∂law g q a b) ≤ B := by
  refine (integral_product g h₀ h₁ a b w).trans ((div_le_iff₀ (vacuum_pos _ _)).mpr ?_)
  rw [active,ContinuousMap.add_apply,zero_add]
  have hz : marked g w (unit b) (unit a) q ≤ 0 := by
    refine marked_bound_at g h₀ w hu _ _ le_rfl fun X Y hXY he => ?_
    rw [sum_unit,sum_unit] at he
    have ht := hXY.length_eq
    rw [List.length_append] at ht
    obtain ⟨k,hk⟩ := hw
    omega
  refine add_le_of_le_of_nonpos ?_ hz
  refine marked_bound_at g h₀ w hu _ _ (mul_nonneg hp (vacuum_pos _ _).le) fun X Y hXY he => ?_
  simp only [Pi.add_apply,Finset.sum_add_distrib,sum_unit,Pi.zero_apply,Finset.sum_const_zero,
    zero_add] at he
  have ht := h Y X (hXY.trans List.perm_append_comm) (by omega)
  have hr : ∀ z ∈ X++Y, q z = 1 := fun z hz => hu z (hXY.mem_iff.mpr hz)
  change tagged g q _ _ ≤ _
  rw [tagged_eq,residual_eq,zero_add,ratePower_add,ratePower_add,
    unit_product X (fun _ hx => hr _ (List.mem_append_left _ hx)),
    unit_product Y (fun _ hy => hr _ (List.mem_append_right _ hy)),monomial_mul,monomial_mul,
    charge_unit,charge_unit,charge_counts,charge_counts,mul_comm B]
  simp only [unit,ratePower_single,Function.comp_apply,hb,Real.sqrt_one,mul_one,one_mul]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) ht) (vacuum_pos _ _).le
  rw [← Current.fourier_inv,inv_div]
  congr 2
  rw [div_pow]
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked
end
