module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Packing.Sweep
import Mathlib.Tactic.Linarith

/-! For a nearest contact at least one of the two label orders
charges that contact. Split the square of its cost between the two
orders, then use the arithmetic mean of the two products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing

open MeasureTheory Finset Function
open scoped ENNReal

variable {I X : Type} [Fintype I] [LinearOrder I] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {Q : X → X → ℝ} {B : ℝ≥0∞}

def back (Q : X → X → ℝ) (x : I → X) (i : I) : ℝ :=
  sweep (I := Iᵒᵈ) Q (fun j => x (OrderDual.ofDual j)) (OrderDual.toDual i)

omit [MeasurableSpace X] in
theorem charge (hq : ∀ x y, 0 ≤ Q x y) (x : I → X) {i j : I} (h : j < i) :
    Q (x i) (x j) ≤ sweep Q x i :=
  (single_le_sum (f := fun k => Q (x i) (x k)) (fun _ _ => hq _ _)
    (mem_filter.mpr ⟨mem_univ j,h⟩)).trans (le_add_of_nonneg_left zero_le_one)

omit [MeasurableSpace X] in
private theorem square (hq : ∀ x y, 0 ≤ Q x y) (x : I → X) (i : I) {D : ℝ}
    (h : D^2 ≤ 1 ∨ ∃ j, j ≠ i ∧ D^2 ≤ Q (x i) (x j)) :
    D^2 ≤ sweep Q x i * back Q x i := by
  have ha := one_le_sweep hq x i
  have hb := one_le_sweep (I := Iᵒᵈ) hq x i
  have hl := le_mul_of_one_le_right (zero_le_one.trans ha) hb
  have hr := le_mul_of_one_le_left (zero_le_one.trans hb) ha
  rcases h with h|⟨j,hji,hj⟩
  · exact h.trans (ha.trans hl)
  rcases lt_or_gt_of_ne hji with h|h
  · exact hj.trans ((charge hq x h).trans hl)
  exact hj.trans ((charge (I := Iᵒᵈ) (i := OrderDual.toDual i) (j := OrderDual.toDual j) hq x h).trans hr)

omit [MeasurableSpace X] in
theorem two_orders (hq : ∀ x y, 0 ≤ Q x y) (x : I → X) (D : I → ℝ)
    (h : ∀ i, (D i)^2 ≤ 1 ∨ ∃ j, j ≠ i ∧ (D i)^2 ≤ Q (x i) (x j)) :
    2 * (∏ i, D i) ≤ (∏ i, sweep Q x i) + ∏ i, back Q x i := by
  let a := ∏ i, sweep Q x i
  let b := ∏ i, back Q x i
  have ha : 0 ≤ a := prod_nonneg fun i _ => zero_le_one.trans (one_le_sweep hq x i)
  have hb : 0 ≤ b := prod_nonneg fun i _ =>
    zero_le_one.trans (one_le_sweep (I := Iᵒᵈ) hq x i)
  have ht : (∏ i, D i)^2 ≤ a*b := by
    unfold a b
    rw [← prod_pow,← prod_mul_distrib]
    exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => square hq x i (h i)
  change _ ≤ a + b
  apply le_of_sq_le_sq _ (add_nonneg ha hb)
  nlinarith only [ht,sq_nonneg (a-b)]

theorem product_bound (hq : ∀ x y, 0 ≤ Q x y) (hm : Measurable (uncurry Q))
    (hB : ∀ y, (∫⁻ z, ENNReal.ofReal (Q z y) ∂μ) ≤ B) (D : (I → X) → I → ℝ)
    (h : ∀ x i, (D x i)^2 ≤ 1 ∨ ∃ j, j ≠ i ∧ (D x i)^2 ≤ Q (x i) (x j)) :
    (∫⁻ x : I → X, ENNReal.ofReal (∏ i, D x i) ∂Measure.pi (fun _ => μ)) ≤
      (1 + Fintype.card I * B)^Fintype.card I := by
  let a (x : I → X) := ∏ i, sweep Q x i
  let b (x : I → X) := ∏ i, back Q x i
  have ha : Measurable fun x => ENNReal.ofReal (a x) :=
    (Finset.measurable_prod _ fun i _ => measurable_sweep hm i).ennreal_ofReal
  have ht (x) : 2 * ENNReal.ofReal (∏ i, D x i) ≤
      ENNReal.ofReal (a x) + ENNReal.ofReal (b x) := by
    have h' := ENNReal.ofReal_le_ofReal (two_orders hq x (D x) (h x))
    rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_ofNat] at h'
    exact h'.trans ENNReal.ofReal_add_le
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)).mp
  refine (lintegral_const_mul_le _ _).trans ?_
  refine (lintegral_mono ht).trans ?_
  rw [lintegral_add_left ha,two_mul]
  exact add_le_add (sweep_bound hq hm hB univ) (sweep_bound (I := Iᵒᵈ) hq hm hB univ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Packing
end
