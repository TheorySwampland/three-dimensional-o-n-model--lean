module

public import ONModel3D.StatisticalMechanics.Susceptibility.Leg.Site

/-! Factor the conditional table into shifted edges and unshifted site weights.
The single retained term then carries the ordinary two-point coefficient. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg

open Finset MeasureTheory PhaseDiagram
open XY.Current (generating insertion complexTest)
open FixedCenter.Five.Angular (bias rate character)
open FixedCenter.Large.Plane (charge shifted tableWeight tablePartition)

variable {V E : Type} [Fintype V] [Fintype E]

theorem edge_weight (u v : E → V) (A t : E → ℝ) (z : V → Circle) :
    generating (character u v) (rate A t) z =
      tableWeight (charge u v) (Sum.elim A 0) (Sum.elim t 0) z := by
  have he : FixedCenter.Five.Angular.amplitude u v A t 1 = rate A t := by
    funext a
    simp [FixedCenter.Five.Angular.amplitude]
  simpa only [he, FixedCenter.Moderate.Exchange.edgeTable,
    Pi.one_apply, Real.sqrt_one, mul_one] using
      FixedCenter.Five.Angular.generating_eq u v A t 1 z

theorem edge_zero (u v : E → V) (A : E → ℝ) (z : V → Circle) :
    generating (character u v) (rate A 0) z =
      (XY.angleWeight (charge u v) (Sum.elim A 0) 1 z : ℂ) := by
  rw [edge_weight]
  simp [tableWeight, XY.angleWeight, shifted]

theorem edge_coefficient (u v : E → V) (A : E → ℝ) (p : XY.Charge V) :
    insertion p (generating (character u v) (rate A 0)) =
      XY.coefficient (charge u v) (Sum.elim A 0) p := by
  have hi : Integrable (fun z =>
      complexTest p z * generating (character u v) (rate A 0) z) (XY.product V) :=
    ((complexTest p).continuous.mul (generating _ _).continuous).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [XY.Current.insertion_apply]
  refine (integral_re hi).symm.trans (integral_congr_ae (.of_forall fun z => ?_))
  simp only [RCLike.re_to_complex, edge_zero, XY.Current.complexTest_apply, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, XY.re]

theorem table_factor (u v : E → V) (A t : E → ℝ) (B : V → ℝ) (z : V → Circle) :
    tableWeight (charge u v) (Sum.elim A B) (Sum.elim t 0) z =
      generating (character u v) (rate A t) z *
        generating (XY.Current.direction XY.evaluation) (XY.Current.rate B) z := by
  rw [edge_weight, XY.Current.generating_angle, XY.angleWeight, Complex.ofReal_exp,
    tableWeight, tableWeight, ← Complex.exp_add]
  refine congrArg Complex.exp ?_
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hs (i : V) : shifted (charge u v (.inr i)) 0 z = (XY.re (XY.evaluation i z) : ℂ) := by
    simp [shifted]
    rfl
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Complex.ofReal_zero, zero_mul,
    sum_const_zero, add_zero, hs, Pi.one_apply, mul_one, Complex.ofReal_sum, Complex.ofReal_mul]

theorem partition_factor (u v : E → V) (A t : E → ℝ) (B : V → ℝ) :
    (tablePartition (charge u v) (Sum.elim A B) (Sum.elim t 0)).re =
      insertion 1 (generating (character u v) (rate A t) *
        generating (XY.Current.direction XY.evaluation) (XY.Current.rate B)) := by
  rw [tablePartition, XY.Current.insertion_apply]
  simp [table_factor]

omit [Fintype E] in
theorem rate_nonneg {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (t : E → ℝ) (a : XY.Current.Arrow E) :
    0 ≤ rate A t a :=
  mul_nonneg (div_nonneg (hA _) zero_le_two) (Real.exp_pos _).le

/-- The unnormalized gain for an arbitrary real height function. -/
theorem table_lower [DecidableEq V] (u v : E → V) {A : E → ℝ} {B : V → ℝ}
    (hA : ∀ e, 0 ≤ A e) (hB : ∀ i, 0 ≤ B i) (g : V → ℝ) (x y : V) :
    B x / 2 * (B y / 2) * (Real.exp (g y - g x) *
      XY.coefficient (charge u v) (Sum.elim A 0) (pair x y)) ≤
      (tablePartition (charge u v) (Sum.elim A B) (Sum.elim (gradient u v g) 0)).re := by
  rw [partition_factor, ← edge_coefficient, ← insertion_gradient]
  exact keep_ends (character u v) (rate_nonneg hA _) hB x y

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Leg
end
