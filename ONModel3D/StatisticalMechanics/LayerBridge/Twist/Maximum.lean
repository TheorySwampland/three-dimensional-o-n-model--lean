module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Focus
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! The aligned system maximizes the normalized pinned density, as in
ising-ii/annulus/twist.md, lines 84–96, (5). Expand the factors of the
focusing kernel against a real character before taking the pinning limit. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open Filter MeasureTheory PhaseDiagram

variable {I E : Type}

private theorem test_mul (p q : XY.Charge I) (z v : Circle) :
    XY.realTest p z * XY.realTest q v =
      (1/2 : ℝ) • (XY.realTest (p*q) (z*v) + XY.realTest (p/q) (z/v)) := by
  ext x
  let a := p x
  let b := q x
  change XY.re (a*z) * XY.re (b*v) = 1/2 * (XY.re (a*b*(z*v)) + XY.re (a/b*(z/v)))
  rw [show a*b*(z*v) = (a*z)*(b*v) by ac_rfl, ← mul_div_mul_comm,
    XY.real_div, XY.real_mul (a*z) (b*v)]
  ring

private def factor (a : I → Circle) (i : I) : C(I → Circle,ℝ) :=
  (2 : ℝ) • (1 : C(I → Circle,ℝ)) + XY.realTest (XY.evaluation i) (a i)⁻¹

private theorem factor_apply (a : I → Circle) (i : I) (x : I → Circle) :
    factor a i x = 2 + XY.re (x i / a i) := by
  change 2 * (1 : ℝ) + XY.re (x i * (a i)⁻¹) = _
  rw [mul_one, div_eq_mul_inv]

private theorem factor_step (L : C(I → Circle,ℝ) →ₗ[ℝ] ℝ) (F : C(I → Circle,ℝ))
    (a : I → Circle) (i : I) (p : XY.Charge I) (u : Circle) :
    L ((factor a i * F) * XY.realTest p u) =
      2 * L (F * XY.realTest p u) + (1/2 : ℝ) *
        (L (F * XY.realTest (XY.evaluation i * p) ((a i)⁻¹ * u)) +
         L (F * XY.realTest (XY.evaluation i / p) ((a i)⁻¹ / u))) := by
  rw [mul_comm (factor a i) F, mul_assoc, factor, add_mul, smul_mul_assoc, one_mul, test_mul]
  simp only [mul_add, mul_smul_comm, map_add, map_smul, smul_eq_mul]

private theorem compare_prod {L M : C(I → Circle,ℝ) →ₗ[ℝ] ℝ}
    (hc : ∀ p u, L (XY.realTest p u) ≤ M (XY.realTest p 1))
    (a : I → Circle) (T : Finset (I × ℕ)) (p : XY.Charge I) (u : Circle) :
    L ((∏ i ∈ T, factor a i.1) * XY.realTest p u) ≤
      M ((∏ i ∈ T, factor 1 i.1) * XY.realTest p 1) := by
  classical
  induction T using Finset.induction_on generalizing p u with
  | empty => simpa only [Finset.prod_empty, one_mul] using hc p u
  | @insert i T hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, factor_step, factor_step]
    simp only [Pi.one_apply, inv_one, mul_one, div_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _ _) zero_le_two)
      (mul_le_mul_of_nonneg_left (add_le_add (ih _ _) (ih _ _)) (by norm_num))

variable [Fintype I] [Fintype E] {A : E → ℝ}

private def avg (q : E → XY.Charge I) (A : E → ℝ) (v : E → Circle) :
    C(I → Circle,ℝ) →ₗ[ℝ] ℝ where
  toFun F := XY.angleAverage q A v F
  map_add' F G := by
    have hi (H : C(I → Circle,ℝ)) :
        Integrable (fun x => H x * XY.angleWeight q A v x) (XY.product I) :=
      (H.continuous.mul (XY.continuous_angleWeight q A v)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    simp only [XY.angleAverage, ContinuousMap.add_apply, add_mul, integral_add (hi F) (hi G),
      add_div]
  map_smul' c F := by
    simp only [XY.angleAverage, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, integral_const_mul, mul_div_assoc]

private theorem compare_kernel (S : Finset I) (q : E → XY.Charge I)
    (hA : ∀ e, 0 ≤ A e) (v : E → Circle) (a : I → Circle) (n : ℕ) :
    (∫ z, kernel S a n z * XY.angleWeight q A v z ∂XY.product I) * XY.partition q A 1 ≤
      (∫ z, kernel S 1 n z * XY.angleWeight q A 1 z ∂XY.product I) * XY.partition q A v := by
  have h := compare_prod (L := avg q A v) (M := avg q A 1)
    (XY.comparison q hA (fun _ => le_rfl) v) a (S ×ˢ Finset.range n) 1 1
  have h1 : XY.realTest (1 : XY.Charge I) 1 = 1 := by
    ext x
    change XY.re (1 * 1) = 1
    simp [XY.re]
  have he (w : E → Circle) (b : I → Circle) :
      avg q A w (∏ i ∈ S ×ˢ Finset.range n, factor b i.1) =
        (∫ z, kernel S b n z * XY.angleWeight q A w z ∂XY.product I) / XY.partition q A w := by
    change XY.angleAverage q A w ((∏ i ∈ S ×ˢ Finset.range n, factor b i.1) :
      C(I → Circle,ℝ)) = _
    simp only [XY.angleAverage, ContinuousMap.prod_apply, ContinuousMap.pow_apply,
      Finset.prod_product, factor_apply, Finset.prod_const, Finset.card_range, kernel]
  rw [h1, mul_one, mul_one, he, he, div_le_div_iff₀ (XY.partition_pos _ _ _)
    (XY.partition_pos _ _ _)] at h
  exact h

private theorem integral_kernel_eq (S : Finset I) (a : I → Circle) (n : ℕ) :
    (∫ z, kernel S 1 n z ∂XY.product I) = ∫ z, kernel S a n z ∂XY.product I := by
  refine Eq.trans ?_ (integral_mul_left_eq_self (kernel S a n) a (μ := XY.product I))
  apply integral_congr_ae
  filter_upwards with z
  apply Finset.prod_congr rfl
  intro i _
  simp only [Pi.one_apply, Pi.mul_apply, div_one, mul_comm (a i) (z i), mul_div_cancel_right]

theorem pinned_max [DecidableEq I] (S : Finset I) (q : E → XY.Charge I)
    (hA : ∀ e, 0 ≤ A e) (v : E → Circle) (a : I → Circle) :
    pinned S (XY.angleWeight q A v) a * XY.partition q A 1 ≤
      pinned S (XY.angleWeight q A 1) 1 * XY.partition q A v := by
  refine le_of_tendsto_of_tendsto
    ((tendsto_kernel S a (XY.continuous_angleWeight q A v)).mul_const (XY.partition q A 1))
    ((tendsto_kernel S 1 (XY.continuous_angleWeight q A 1)).mul_const (XY.partition q A v))
    (Eventually.of_forall fun n => ?_)
  simp only [div_mul_eq_mul_div, integral_kernel_eq S a n]
  exact div_le_div_of_nonneg_right (compare_kernel S q hA v a n) (kernel_integral_pos S a n).le

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
