module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive.Later

/-! Odd products of the times spent after the radii q. Their integral over the
path law is the marked table read from q, which at q itself keeps only the
second harmonics, so the usual sign splitting applies with the radius factors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive

open MeasureTheory Filter
open Bridge Bridge.Occupation Sector Arm
open StatisticalMechanics.PhaseDiagram XY XY.Current
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E) {q : I → ℝ}

/-- The time at x after the radii q, read on the final radii. -/
def lapse (q : I → ℝ) (x : I) (h : History I) : ℝ := max 0 (q x - h 0 x)

omit [Fintype I] [DecidableEq I] in
theorem measurable_lapse (q : I → ℝ) (x : I) : Measurable (lapse q x) :=
  measurable_const.max (measurable_const.sub ((measurable_pi_apply x).comp (measurable_pi_apply 0)))

omit [Fintype I] [DecidableEq I] in
theorem lapse_product_measurable (q : I → ℝ) (w : List I) :
    Measurable (fun h => (w.map fun x => lapse q x h).prod) := by
  induction w with
  | nil => exact measurable_const
  | cons x w ih => exact (measurable_lapse q x).mul ih

omit [Fintype I] [DecidableEq I] in
theorem lapse_product_nonneg (q : I → ℝ) (w : List I) (h : History I) :
    0 ≤ (w.map fun x => lapse q x h).prod := by
  induction w with
  | nil => exact zero_le_one
  | cons x w ih =>
    simp only [List.map_cons,List.prod_cons]
    exact mul_nonneg (le_max_left _ _) ih

theorem integral_lapse (hq : 0 ≤ q) (a b : I) (w : List I) :
    (∫ h, (w.map fun x => lapse q x h).prod ∂Marked.law g q a b) ≤
      active a (laterMarked g q w) (unit b) 0 q / vacuum g q := by
  rw [Marked.law_read g _ _ (lapse_product_measurable q w) (lapse_product_nonneg q w)]
  have hp : 0 ≤ active a (laterMarked g q w) (unit b) 0 q :=
    add_nonneg (laterMarked_nonneg g hq le_rfl _ _ _) (laterMarked_nonneg g hq le_rfl _ _ _)
  refine div_le_div_of_nonneg_right ?_ (vacuum_pos _ _).le
  refine le_trans ?_ (ENNReal.toReal_ofReal hp).le
  apply ENNReal.toReal_mono ENNReal.ofReal_ne_top
  rw [← later_identity g hq]
  refine lintegral_mono_ae ?_
  filter_upwards [Walk.paths_bound g a b (h := initial q) hq] with h hh
  have he : (w.map fun x => lapse q x h).prod = (w.map fun x => q x - h 0 x).prod := by
    congr 1
    exact List.map_congr_left fun x _ => max_eq_right (sub_nonneg.mpr (hh.2 x))
  rw [he]
  exact ENNReal.ofReal_le_ofReal ((mul_comm _ _).le.trans (laterMarked_lower g hh.1 hh.2 w))

theorem counts_product (hq : 0 ≤ q) (w : List I) :
    ratePower (Real.sqrt ∘ q) (counts w) = (w.map q).prod := by
  induction w with
  | nil => simp [counts,ratePower]
  | cons x w ih =>
    rw [counts,ratePower_add,double,ratePower_add,ih,List.map_cons,List.prod_cons]
    simp only [unit,ratePower_single,Function.comp_apply]
    rw [← sq,Real.sq_sqrt (hq x)]

/-- Odd moments of the times after the radii q. -/
theorem odd_lapse (h₀ : 0 ≤ q) (a b : I) (w : List I) (hw : Odd w.length)
    {B : ℝ} (hp : 0 ≤ B) (h : ∀ X Y : List I, w.Perm (X++Y) → X.length = Y.length+1 →
      Real.sqrt (q a) * Real.sqrt (q b) * ((X++Y).map q).prod * XY.fourier g.charge (g.weaken q)
        ((labels X / labels Y)^2 / (evaluation a * evaluation b)) ≤ B) :
    (∫ u, (w.map fun x => lapse q x u).prod ∂Marked.law g q a b) ≤ B := by
  refine (integral_lapse g h₀ a b w).trans ((div_le_iff₀ (vacuum_pos _ _)).mpr ?_)
  rw [active,ContinuousMap.add_apply,zero_add]
  have hz : laterMarked g q w (unit b) (unit a) q ≤ 0 := by
    refine laterMarked_bound g h₀ w _ _ le_rfl fun X Y hXY he => ?_
    rw [sum_unit,sum_unit] at he
    have ht := hXY.length_eq
    rw [List.length_append] at ht
    obtain ⟨k,hk⟩ := hw
    omega
  refine add_le_of_le_of_nonpos ?_ hz
  refine laterMarked_bound g h₀ w _ _ (mul_nonneg hp (vacuum_pos _ _).le) fun X Y hXY he => ?_
  simp only [Pi.add_apply,Finset.sum_add_distrib,sum_unit,Pi.zero_apply,Finset.sum_const_zero,
    zero_add] at he
  have ht := h Y X (hXY.trans List.perm_append_comm) (by omega)
  change tagged g q _ _ ≤ _
  rw [tagged_eq,residual_eq,zero_add,ratePower_add,ratePower_add,counts_product h₀,
    counts_product h₀,monomial_mul,monomial_mul,charge_unit,charge_unit,charge_counts,
    charge_counts,mul_comm B]
  simp only [unit,ratePower_single,Function.comp_apply]
  refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) ht) (vacuum_pos _ _).le
  rw [List.map_append,List.prod_append,← Current.fourier_inv,inv_div]
  have hw' : XY.fourier g.charge (g.weaken q)
      (labels Y ^ 2 / (evaluation b * evaluation a * labels X ^ 2)) =
      XY.fourier g.charge (g.weaken q)
        ((labels Y / labels X) ^ 2 / (evaluation a * evaluation b)) := by
    congr 1
    rw [div_pow]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  rw [hw']
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Adaptive
end
