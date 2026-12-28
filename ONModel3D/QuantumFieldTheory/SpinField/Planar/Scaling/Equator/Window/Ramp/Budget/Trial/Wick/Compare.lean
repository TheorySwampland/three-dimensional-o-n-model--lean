module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Comparison

/-!
# Products of legs in two angular weights

Each leg is a finite combination of real parts of characters with arbitrary
phases. The product formula for two real parts reduces a product of legs to
single characters. Ginibre's comparison then bounds its mean at any phases by
the mean of the aligned legs with the absolute coefficients and the larger
couplings.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick

open Finset MeasureTheory
open StatisticalMechanics StatisticalMechanics.PhaseDiagram StatisticalMechanics.PhaseDiagram.XY

variable {I E Y ι : Type} [Fintype I] [Fintype E] [Fintype Y]

/-- A combination of characters with one phase each. -/
def ray (e : Y → Charge I) (c : Y → ℝ) (w : Y → Circle) (x : I → Circle) : ℝ :=
  ∑ y, c y * realTest (e y) (w y) x

omit [Fintype I] in
theorem continuous_ray (e : Y → Charge I) (c : Y → ℝ) (w : Y → Circle) :
    Continuous (ray e c w) :=
  continuous_finsetSum _ fun y _ => continuous_const.mul (realTest (e y) (w y)).continuous

omit [Fintype I] in
theorem realTest_mul (p q : Charge I) (z v : Circle) (x : I → Circle) :
    realTest p z x * realTest q v x =
      1 / 2 * (realTest (p * q) (z * v) x + realTest (p / q) (z / v) x) := by
  let a := p x * z
  let b := q x * v
  have h : re a * re b = 1 / 2 * (re (a * b) + re (a / b)) := by
    simp only [re, div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]
    ring
  change re a * re b = 1 / 2 * (re (p x * q x * (z * v)) + re (p x / q x * (z / v)))
  rw [h, mul_mul_mul_comm, ← mul_div_mul_comm]

theorem average_combine (q : E → Charge I) (A : E → ℝ) (z : E → Circle) (c : Y → ℝ)
    {F G : Y → (I → Circle) → ℝ} (hF : ∀ y, Continuous (F y)) (hG : ∀ y, Continuous (G y)) :
    angleAverage q A z (fun x => ∑ y, c y * (1 / 2 * (F y x + G y x))) =
      ∑ y, c y * (1 / 2 * (angleAverage q A z (F y) + angleAverage q A z (G y))) := by
  let W := angleWeight q A z
  have hW : Continuous W := continuous_angleWeight q A z
  have hi {H : (I → Circle) → ℝ} (h : Continuous H) :
      Integrable (fun x => H x * W x) (product I) :=
    (h.mul hW).integrable_of_hasCompactSupport (.of_compactSpace _)
  have he : (∫ x, (∑ y, c y * (1 / 2 * (F y x + G y x))) * W x ∂product I) =
      ∑ y, c y * (1 / 2 * ((∫ x, F y x * W x ∂product I) + ∫ x, G y x * W x ∂product I)) := by
    simp only [sum_mul]
    rw [integral_finsetSum _ fun y _ =>
      hi (H := fun x => c y * (1 / 2 * (F y x + G y x)))
        (continuous_const.mul (continuous_const.mul ((hF y).add (hG y))))]
    refine sum_congr rfl fun y _ => ?_
    rw [← integral_add (hi (hF y)) (hi (hG y)), ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun x => by ring)
  unfold angleAverage
  rw [he, sum_div]
  exact sum_congr rfl fun y _ => by ring

variable {A B : E → ℝ}

theorem single_abs (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (v : E → Circle) (p : Charge I) (u : Circle) :
    |angleAverage q B v (realTest p u)| ≤ angleAverage q A 1 (realTest p 1) := by
  refine abs_le.mpr ⟨?_, comparison q hB hA v p u⟩
  have h := comparison q hB hA v p (-u)
  have he : angleAverage q B v (realTest p (-u)) = -angleAverage q B v (realTest p u) := by
    unfold angleAverage
    rw [← neg_div, ← integral_neg]
    refine congrArg (· / _) (integral_congr_ae (.of_forall fun x => ?_))
    change re (p x * -u) * _ = -(re (p x * u) * _)
    rw [mul_neg]
    exact neg_mul _ _
  rw [he] at h
  linarith only [h]

variable [DecidableEq ι]

/-- A product of legs at any phases against the aligned product. -/
theorem product_abs (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (v : E → Circle) (e : Y → Charge I) {c C : ι → Y → ℝ} (hc : ∀ i y, |c i y| ≤ C i y)
    (w : ι → Y → Circle) (S : Finset ι) (p : Charge I) (u : Circle) :
    |angleAverage q B v (fun x => (∏ i ∈ S, ray e (c i) (w i) x) * realTest p u x)| ≤
      angleAverage q A 1 (fun x => (∏ i ∈ S, ray e (C i) 1 x) * realTest p 1 x) := by
  induction S using Finset.induction_on generalizing p u with
  | empty => simpa only [prod_empty, one_mul] using single_abs q hB hA v p u
  | @insert i S hi ih =>
    have hs (c : ι → Y → ℝ) (w : ι → Y → Circle) (u : Circle) :
        (fun x => (∏ j ∈ insert i S, ray e (c j) (w j) x) * realTest p u x) = fun x =>
          ∑ y, c i y * (1 / 2 * ((∏ j ∈ S, ray e (c j) (w j) x) *
            realTest (e y * p) (w i y * u) x + (∏ j ∈ S, ray e (c j) (w j) x) *
              realTest (e y / p) (w i y / u) x)) := by
      funext x
      rw [prod_insert hi, ray, sum_mul, sum_mul]
      refine sum_congr rfl fun y _ => ?_
      rw [← mul_add, mul_left_comm (1 / 2 : ℝ), ← realTest_mul]
      ring
    have hp (c : ι → Y → ℝ) (w : ι → Y → Circle) (p : Charge I) (u : Circle) :
        Continuous fun x => (∏ j ∈ S, ray e (c j) (w j) x) * realTest p u x :=
      (continuous_finsetProd S fun j _ => continuous_ray e (c j) (w j)).mul
        (realTest p u).continuous
    rw [hs c w u, average_combine q B v (c i) (fun y => hp c w _ _) fun y => hp c w _ _,
      hs C (fun _ => 1) 1, average_combine q A 1 (C i) (fun y => hp C (fun _ => 1) _ _)
        fun y => hp C (fun _ => 1) _ _]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    simp only [Pi.one_apply, mul_one, div_one]
    refine mul_le_mul (hc i y) (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (ih _ _) (ih _ _))) (by norm_num)) (by positivity)
      ((abs_nonneg _).trans (hc i y))

/-- The same without the additional character. -/
theorem product_le (q : E → Charge I) (hB : ∀ e, 0 ≤ B e) (hA : ∀ e, B e ≤ A e)
    (v : E → Circle) (e : Y → Charge I) {c C : ι → Y → ℝ} (hc : ∀ i y, |c i y| ≤ C i y)
    (w : ι → Y → Circle) (S : Finset ι) :
    |angleAverage q B v (fun x => ∏ i ∈ S, ray e (c i) (w i) x)| ≤
      angleAverage q A 1 (fun x => ∏ i ∈ S, ray e (C i) 1 x) := by
  have h := product_abs q hB hA v e hc w S 1 1
  have h₁ (x : I → Circle) : realTest (1 : Charge I) 1 x = 1 := by
    change ((1 * 1 : Circle) : ℂ).re = 1
    simp
  simpa only [h₁, mul_one] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wick
end
