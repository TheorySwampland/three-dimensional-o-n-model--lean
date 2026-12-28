module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Power
import Mathlib.Tactic.Ring

/-! The two phase templates use the same exponential dot-product
kernel, allowing a difference of two uncharged rows in Cauchy–Schwarz. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram

open MeasureTheory StatisticalMechanics PhaseDiagram XY ReflectionKernel DotKernel

variable {I E : Type}

def factor (A : E → ℝ) (e : E) : C(E → Circle, ℝ) :=
  ⟨fun w => Real.sqrt (2 * A e) * re (w e),
    continuous_const.mul (continuous_re.comp (continuous_apply e))⟩

def phase (q : E → Charge I) (z : E → Circle) : C(I → Circle, E → Circle) :=
  ⟨fun x e => q e x * z e,
    continuous_pi fun e => (map_continuous (q e)).mul continuous_const⟩

variable [Fintype I] [Fintype E] {A : E → ℝ}

def row (q : E → Charge I) (z : E → Circle) (p : Charge I) :
    C(E → Circle, ℝ) →L[ℝ] ℝ :=
  functional (product I) (realTest p 1) (phase q z)

def pair (q : E → Charge I) (A : E → ℝ) (z w : E → Circle) (p r : Charge I) : ℝ :=
  pairing (row q z p) (row q w r) (exponential 1 (factor A))

omit [Fintype I] in
theorem paired_weight (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (z w : E → Circle)
    (x y : I → Circle) :
    Real.exp (∑ e, factor A e (phase q z x) * factor A e (phase q w y)) =
      angleWeight q A (z/w) (x/y) * angleWeight q A (z*w) (x*y) := by
  rw [angleWeight, angleWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [factor, phase, ContinuousMap.coe_mk, map_div, map_mul, Pi.div_apply, Pi.mul_apply]
  rw [show q e x / q e y * (z e / w e) = (q e x * z e) / (q e y * w e) from
      div_mul_div_comm _ _ _ _,
    show q e x * q e y * (z e * w e) = (q e x * z e) * (q e y * w e) by ac_rfl,
    real_div, real_mul (q e x * z e) (q e y * w e)]
  have h := Real.sq_sqrt (mul_nonneg zero_le_two (hA e))
  rw [show ∀ a b c : ℝ, a * b * (a * c) = a ^ 2 * (b * c) from by intros; ring, h]
  ring

theorem pair_eq (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (z w : E → Circle)
    (p r : Charge I) :
    pair q A z w p r = ∫ x, ∫ y, re (p x) * re (r y) *
      (angleWeight q A (z/w) (x/y) * angleWeight q A (z*w) (x*y))
        ∂product I ∂product I := by
  rw [pair, row, row, pairing_functional, ReflectionKernel.integral]
  simp only [ContinuousMap.comp_apply, one_mul, paired_weight q hA z w,
    realTest, ContinuousMap.coe_mk, mul_one]

theorem pair_comm (q : E → Charge I) (A : E → ℝ) (z w : E → Circle) (p r : Charge I) :
    pair q A z w p r = pair q A w z r p := by
  unfold pair row
  rw [pairing_functional, pairing_functional, integral_comm]

omit [Fintype E] in
private theorem pairing_difference (L M N : C(E → Circle, ℝ) →L[ℝ] ℝ)
    (K : C(E → Circle, C(E → Circle, ℝ))) :
    pairing L (M-N) K = pairing L M K - pairing L N K := by
  have he : ContinuousLinearMap.compLeftContinuous ℝ (E → Circle) (M-N) K =
      ContinuousLinearMap.compLeftContinuous ℝ (E → Circle) M K -
        ContinuousLinearMap.compLeftContinuous ℝ (E → Circle) N K := by
    ext x
    rfl
  rw [pairing, he, map_sub]
  rfl

/-- Two template phases sit in the same Gram matrix. The difference
of their zero rows is paired with a charged row of the first phase. -/
theorem difference (q : E → Charge I) (A : E → ℝ) (z w : E → Circle) (p : Charge I) :
    0 ≤ pair q A z z 1 1 - pair q A z w 1 1 -
      (pair q A w z 1 1 - pair q A w w 1 1) ∧
    (pair q A z z p 1 - pair q A z w p 1) ^ 2 ≤
      pair q A z z p p * (pair q A z z 1 1 - pair q A z w 1 1 -
        (pair q A w z 1 1 - pair q A w w 1 1)) := by
  let L := row q z p
  let M := row q z 1 - row q w 1
  let K := exponential 1 (factor A)
  have he : pairing M L K = pairing L M K := by
    rw [show M = row q z 1 - row q w 1 from rfl, pairing_difference]
    change pair q A z z 1 p - pair q A w z 1 p =
      pair q A z z p 1 - pair q A z w p 1
    rw [pair_comm q A z z 1 p, pair_comm q A w z 1 p]
  have hi : 0 ≤ both M K := ReflectionKernel.nonneg zero_le_one _ _
  have hs : pairing L M K ^ 2 ≤ pairing L L K * both M K :=
    pairing_sq_le zero_le_one (factor A) L M he
  unfold M at hi hs
  rw [both_sub] at hi
  rw [pairing_difference, both_sub] at hs
  exact ⟨hi,hs⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram
end
