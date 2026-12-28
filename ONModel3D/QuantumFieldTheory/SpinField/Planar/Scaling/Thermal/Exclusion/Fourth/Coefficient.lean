module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth.Graph
import Mathlib.Tactic.Ring

/-! Comparison for a single coefficient. The nonnegative Taylor cost
belongs to the list of graph edges, independently of their colours.
The remaining assignment factors form a probability distribution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open scoped Topology ComplexConjugate

open Finset NonGaussian.Bridge

variable {I J V E : Type} [Fintype I] [Fintype J] [Fintype V] [Fintype E]
  [DecidableEq E] (g : NonGaussian.Bridge.Graph V E) (d : I → Fin 2) (p q : I → V)
  {A : Finset (Bit E → Bool)}

private theorem sum_all_assign (e : J → E) (f : J → Fin 2) :
    (∑ w : Bit E → Bool, ∫ z,
      Coin.assign (lift e f) (interaction g z) w * jointWord g d p q e f z ∂XY.product V) =
      mean (source false d p q * chain false (g.left ∘ e) (g.right ∘ e) f) := by
  have hi (w : Bit E → Bool) : Integrable (fun z =>
      Coin.assign (lift e f) (interaction g z) w * jointWord g d p q e f z) (XY.product V) :=
    ((Coin.continuous_assign _ (continuous_interaction g) w).mul
      (continuous_realWord _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_finsetSum _ fun w _ => hi w, source_mean]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [← sum_mul, Coin.sum_assign, one_mul, jointWord_eq, source_real, Complex.ofReal_re]

private theorem sum_selected (hA : ∀ w ∈ A, Safe g d p q w) (e : J → E) (f : J → Fin 2) :
    (∑ w ∈ A, ∫ z, Coin.assign (lift e f) (interaction g z) w *
      jointWord g d p q e f z ∂XY.product V) ≤
      weighted false d p q (g.left ∘ e) (g.right ∘ e) f := by
  classical
  by_cases h : Allowed d p q (g.left ∘ e) (g.right ∘ e) f
  · simp only [weighted, h, or_true, ite_true]
    rw [← sum_all_assign]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ A) fun w _ _ =>
      assigned_nonneg g d p q e f w
  · have hz (w) (hw : w ∈ A) (z : Config V) :
        Coin.assign (lift e f) (interaction g z) w = 0 :=
      Classical.byContradiction fun hn => h (allowed g (hA w hw) hn)
    have he := Finset.sum_eq_zero (s := A) (f := fun w => ∫ z,
      Coin.assign (lift e f) (interaction g z) w * jointWord g d p q e f z ∂XY.product V)
      (fun w hw => by simp [hz w hw])
    simp [he, weighted, h]

theorem interaction_bound (hA : ∀ w ∈ A, Safe g d p q w) (e : J → E) (f : J → Fin 2) :
    (∑ w ∈ A, ∫ z, realWord d p q z *
      (Coin.assign (lift e f) (interaction g z) w * ∏ i, interaction g z (lift e f i))
        ∂XY.product V) ≤
      (∏ j, g.coupling (e j)) * weighted false d p q (g.left ∘ e) (g.right ∘ e) f := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_selected g d p q hA e f)
    (prod_nonneg fun _ _ => g.nonneg _))
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun w _ => ?_)
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [jointWord_eq, interaction_prod]
  ring

omit [Fintype E] [DecidableEq E] in
theorem interaction_value (e : J → E) (f : J → Fin 2) :
    (∫ z, (source true d p q z).re * (∏ i, interaction g z (lift e f i)) ∂XY.product V) =
      (∏ j, g.coupling (e j)) *
        mean (source true d p q * chain false (g.left ∘ e) (g.right ∘ e) f) := by
  rw [source_mean, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [interaction_prod]
  ring

variable [DecidableEq J]

omit [Fintype V] [Fintype I] [DecidableEq E] in
private theorem split_bit (F : (J → Bit E) → ℝ) :
    ∑ a, F a = ∑ e : J → E, ∑ f : J → Fin 2, F (lift e f) := by
  let g := Equiv.arrowProdEquivProdArrow J (fun _ => E) (fun _ => Fin 2)
  rw [← g.symm.sum_comp F, Fintype.sum_prod_type]
  rfl

theorem coefficient (hA : ∀ w ∈ A, Safe g d p q w) :
    (∑ w ∈ A, ∑ a : J → Bit E, ∫ z, realWord d p q z *
      (Coin.assign a (interaction g z) w * ∏ i, interaction g z (a i)) ∂XY.product V) ≤
      ∑ a : J → Bit E, ∫ z, (source true d p q z).re * (∏ i, interaction g z (a i))
        ∂XY.product V := by
  classical
  rw [sum_comm, split_bit, split_bit (J := J) (E := E)
    (fun a => ∫ z, (source true d p q z).re * (∏ i, interaction g z (a i)) ∂XY.product V)]
  refine sum_le_sum fun e _ => ?_
  refine (sum_le_sum fun f _ => interaction_bound g d p q hA e f).trans ?_
  simp only [interaction_value, ← mul_sum]
  rw [← total_chain]
  exact mul_le_mul_of_nonneg_left (uniform_compare ..) (prod_nonneg fun _ _ => g.nonneg _)

omit [Fintype J] [DecidableEq J] in
/-- Coefficientwise domination of the numerator. Both sums are
integrated against the same product of circle measures. -/
theorem density (hA : ∀ w ∈ A, Safe g d p q w) :
    (∑ w ∈ A, ∫ z, realWord d p q z *
      (∏ a, Coin.mass (interaction g z a) (w a)) ∂XY.product V) ≤
      ∫ z, (source true d p q z).re * Real.exp (∑ a, interaction g z a) ∂XY.product V := by
  have hl := hasSum_sum (s := A) fun w _ =>
    Coin.integral_mass (μ := XY.product V) (continuous_interaction g)
      (continuous_realWord d p q) w
  have hr := Coin.integral_exp (μ := XY.product V) (continuous_interaction g)
    (Complex.continuous_re.comp (source true d p q).continuous)
  refine hasSum_le (fun n => ?_) hl hr
  rw [← sum_div]
  exact div_le_div_of_nonneg_right (coefficient (J := Fin n) g d p q hA) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Fourth
end
