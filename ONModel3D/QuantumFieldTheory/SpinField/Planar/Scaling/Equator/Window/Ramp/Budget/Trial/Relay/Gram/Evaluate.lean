module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Evaluation of the template Gram matrix by double angles.
The diagonal of the charged real row uses comparison at its own phase. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram

open MeasureTheory StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

def cosine (q : E → Charge I) (A : E → ℝ) (z : E → Circle) (p : Charge I) : ℝ :=
  ∫ x, re (p x) * angleWeight q A z x ∂product I

def sine (q : E → Charge I) (A : E → ℝ) (z : E → Circle) (p : Charge I) : ℝ :=
  ∫ x, im (p x) * angleWeight q A z x ∂product I

theorem cosine_one (q : E → Charge I) (A : E → ℝ) (z : E → Circle) :
    cosine q A z 1 = partition q A z := by
  simp [cosine, partition, re]

theorem cosine_bound (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (z : E → Circle)
    (p : Charge I) :
    cosine q A z p * partition q A 1 ≤ partition q A z * cosine q A 1 p := by
  have he := comparison q hA (fun _ => le_rfl) z p 1
  rw [angleAverage, angleAverage, div_le_div_iff₀ (XY.partition_pos _ _ _) (XY.partition_pos _ _ _)] at he
  rw [mul_comm (partition _ _ z)]
  simpa only [realTest, ContinuousMap.coe_mk, mul_one, cosine] using he

omit [Fintype I] in
private theorem one_at (x : I → Circle) : (1 : Charge I) x = 1 := rfl

theorem pair_zero (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (z w : E → Circle) :
    pair q A z w 1 1 = partition q A (z / w) * partition q A (z * w) := by
  let H := fun v : (I → Circle) × (I → Circle) =>
    angleWeight q A (z / w) v.1 * angleWeight q A (z * w) v.2
  have hc : Continuous H := ((continuous_angleWeight _ _ _).comp continuous_fst).mul
    ((continuous_angleWeight _ _ _).comp continuous_snd)
  rw [pair_eq q hA]
  simpa only [H, one_at, re, Circle.coe_one, Complex.one_re,
    one_mul, integral_const_mul, integral_mul_const, partition] using integral_doubleAngles hc

private theorem cross_integral (q : E → Charge I) (A : E → ℝ) (z w : E → Circle)
    (p : Charge I) :
    (∫ x, ∫ y, re (p x * p y) * (angleWeight q A z x * angleWeight q A w y)
      ∂product I ∂product I) =
        cosine q A z p * cosine q A w p - sine q A z p * sine q A w p := by
  have he (x y : I → Circle) :
      re (p x * p y) * (angleWeight q A z x * angleWeight q A w y) =
        re (p x) * angleWeight q A z x * (re (p y) * angleWeight q A w y) -
        im (p x) * angleWeight q A z x * (im (p y) * angleWeight q A w y) := by
    rw [real_mul]
    ring
  have hi (v : E → Circle) {f : Circle → ℝ} (hf : Continuous f) :
      Integrable (fun x => f (p x) * angleWeight q A v x) (product I) :=
    ((hf.comp (map_continuous p)).mul (continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp_rw [he, integral_sub ((hi w continuous_re).const_mul _)
    ((hi w continuous_im).const_mul _), integral_const_mul]
  rw [integral_sub ((hi z continuous_re).mul_const _) ((hi z continuous_im).mul_const _),
    integral_mul_const, integral_mul_const]
  rfl

theorem pair_twice (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (z w : E → Circle)
    (p : Charge I) :
    pair q A z w (p ^ 2) 1 =
      cosine q A (z/w) p * cosine q A (z*w) p - sine q A (z/w) p * sine q A (z*w) p := by
  let H := fun v : (I → Circle) × (I → Circle) =>
    re (p v.1 * p v.2) * (angleWeight q A (z / w) v.1 * angleWeight q A (z * w) v.2)
  have hp := map_continuous p
  have hc : Continuous H :=
    (continuous_re.comp ((hp.comp continuous_fst).mul (hp.comp continuous_snd))).mul
      (((continuous_angleWeight _ _ _).comp continuous_fst).mul
        ((continuous_angleWeight _ _ _).comp continuous_snd))
  have h (x y : I → Circle) : p (x / y) * p (x * y) = p x ^ 2 := by
    rw [map_div, map_mul, mul_comm (p x) (p y), ← mul_assoc, div_mul_cancel, sq]
  rw [pair_eq q hA]
  refine Eq.trans ?_ ((integral_doubleAngles hc).trans (cross_integral q A _ _ p))
  have h1 : re 1 = 1 := rfl
  simp only [H, h, ContinuousMonoidHom.pow_apply, one_at, h1, mul_one]

private theorem diagonal_integral (q : E → Charge I) (A : E → ℝ) (z w : E → Circle)
    (p : Charge I) :
    (∫ x, ∫ y, (re (p x) + re (p y)) * (angleWeight q A z x * angleWeight q A w y)
      ∂product I ∂product I) =
        cosine q A z p * partition q A w + partition q A z * cosine q A w p := by
  have he (x y : I → Circle) :
      (re (p x) + re (p y)) * (angleWeight q A z x * angleWeight q A w y) =
        re (p x) * angleWeight q A z x * angleWeight q A w y +
        angleWeight q A z x * (re (p y) * angleWeight q A w y) := by ring
  have hi (v : E → Circle) : Integrable (angleWeight q A v) (product I) :=
    (continuous_angleWeight _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj (v : E → Circle) :
      Integrable (fun x => re (p x) * angleWeight q A v x) (product I) :=
    ((continuous_re.comp (map_continuous p)).mul
      (continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [he, integral_add ((hi w).const_mul _) ((hj w).const_mul _), integral_const_mul]
  rw [integral_add ((hj z).mul_const _) ((hi z).mul_const _),
    integral_mul_const, integral_mul_const]
  rfl

theorem pair_diagonal (q : E → Charge I) (hA : ∀ e, 0 ≤ A e) (z : E → Circle)
    (p : Charge I) :
    pair q A z z p p ≤ partition q A (z * z) * cosine q A 1 p := by
  let H := fun v : (I → Circle) × (I → Circle) =>
    (re (p v.1) + re (p v.2)) * (angleWeight q A 1 v.1 * angleWeight q A (z * z) v.2)
  have hp := continuous_re.comp (map_continuous p)
  have hc : Continuous H :=
    ((hp.comp continuous_fst).add (hp.comp continuous_snd)).mul
      (((continuous_angleWeight _ _ _).comp continuous_fst).mul
        ((continuous_angleWeight _ _ _).comp continuous_snd))
  have h (x y : I → Circle) : re (p (x / y)) + re (p (x * y)) = 2 * re (p x) * re (p y) := by
    rw [map_div, map_mul, real_div, real_mul]
    ring
  have ht := (integral_doubleAngles hc).trans (diagonal_integral q A _ _ p)
  have he : 2 * pair q A z z p p =
      cosine q A 1 p * partition q A (z*z) + partition q A 1 * cosine q A (z*z) p := by
    rw [pair_eq q hA, div_self']
    simpa only [H, h, mul_assoc, integral_const_mul] using ht
  linarith only [he, cosine_bound q hA (z*z) p]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Gram
end
