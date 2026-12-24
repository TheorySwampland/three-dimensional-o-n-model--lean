module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadratic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Quadrant
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Radial.RotorAssociation
import Mathlib.Tactic.Ring

/-! Angles relative to one site. The field becomes a coupling to an additional
angle, and the product of two sines keeps nonnegative coefficients. Together
with the association of cosines this gives the third inequality of
uniform-phase-diagram/arm/rotation.md, (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane

open MeasureTheory LeeYang PhaseDiagram

variable {I E : Type} [Fintype I] {N : ℕ+} {a b : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ}

open Classical in
/-- The coordinates in which the angle at `i` is zero. -/
def pinned (i : I) (y : I → Circle) (k : I) : Circle := if k = i then 1 else y k

/-- The change of variables. The value at `i` is the angle of the field. -/
def relative (i : I) : (I → Circle) →* (I → Circle) where
  toFun y k := pinned i y k * (y i)⁻¹
  map_one' := by
    funext k
    simp [pinned]
  map_mul' y z := by
    funext k
    by_cases hk : k = i <;> simp [pinned, hk, mul_comm, mul_left_comm, mul_assoc]

omit [Fintype I] in
theorem relative_self (i : I) (y : I → Circle) : relative i y i = (y i)⁻¹ := by
  change pinned i y i * (y i)⁻¹ = _
  simp [pinned]

omit [Fintype I] in
theorem relative_div (i : I) (y : I → Circle) (k l : I) :
    relative i y k / relative i y l = pinned i y k / pinned i y l :=
  mul_div_mul_right_eq_div _ _ _

omit [Fintype I] in
theorem relative_surjective (i : I) : Function.Surjective (relative i) := by
  classical
  intro x
  refine ⟨fun k => if k = i then (x i)⁻¹ else x k * (x i)⁻¹, ?_⟩
  funext k
  change pinned i _ k * _⁻¹ = x k
  by_cases hk : k = i
  · subst k
    simp [pinned]
  · simp [pinned, hk]

omit [Fintype I] in
theorem continuous_relative (i : I) : Continuous (relative i) := by
  refine continuous_pi fun k => ?_
  change Continuous fun y : I → Circle => pinned i y k * (y i)⁻¹
  refine Continuous.mul ?_ (continuous_apply i).inv
  by_cases hk : k = i
  · simp only [pinned, ite_eq_left hk]
    exact continuous_const
  · simp only [pinned, ite_eq_right hk]
    exact continuous_apply k

theorem integral_relative (i : I) {K : (I → Circle) → ℝ} (hK : Continuous K) :
    (∫ y, K (relative i y) ∂XY.product I) = ∫ x, K x ∂XY.product I := by
  have hm : MeasurePreserving (relative i) (XY.product I) (XY.product I) :=
    MonoidHom.measurePreserving (continuous_relative i) (relative_surjective i) rfl
  rw [← integral_map hm.aemeasurable hK.aestronglyMeasurable, hm.map_eq]

open Classical in
/-- The first coordinate of a pinned angle. -/
def pinnedCosine (i k : I) : C(I → Circle,ℝ) :=
  if k = i then ContinuousMap.const _ 1 else cosine k

open Classical in
/-- The second coordinate of a pinned angle. -/
def pinnedSine (i k : I) : C(I → Circle,ℝ) :=
  if k = i then ContinuousMap.const _ 0 else sine k

omit [Fintype I] in
theorem pinnedCosine_apply (i k : I) (y : I → Circle) :
    pinnedCosine i k y = XY.re (pinned i y k) := by
  by_cases hk : k = i
  · simp [pinnedCosine, pinned, hk, XY.re]
  · simp [pinnedCosine, pinned, hk, cosine]

omit [Fintype I] in
theorem pinnedSine_apply (i k : I) (y : I → Circle) :
    pinnedSine i k y = XY.im (pinned i y k) := by
  by_cases hk : k = i
  · simp [pinnedSine, pinned, hk, XY.im]
  · simp [pinnedSine, pinned, hk, sine]

theorem pinnedCosine_mem (i k : I) : pinnedCosine i k ∈ quadrant I := by
  unfold pinnedCosine
  split
  · exact quadrant_const zero_le_one
  · exact quadrant_cosine k

theorem pinnedSine_mem (i k : I) : pinnedSine i k ∈ quadrant I := by
  unfold pinnedSine
  split
  · exact quadrant_const le_rfl
  · exact quadrant_sine k

variable [Fintype E]

/-- The exponent in the relative angles. -/
def exponent (u v : E → I) (A : E ⊕ I → ℝ) (i : I) : C(I → Circle,ℝ) :=
  (∑ e, ContinuousMap.const _ (A (.inl e)) *
    (pinnedCosine i (u e) * pinnedCosine i (v e) + pinnedSine i (u e) * pinnedSine i (v e))) +
  ∑ k, ContinuousMap.const _ (A (.inr k)) *
    (pinnedCosine i k * cosine i + pinnedSine i k * sine i)

theorem exponent_mem (u v : E → I) {A : E ⊕ I → ℝ} (hA : ∀ k, 0 ≤ A k) (i : I) :
    exponent u v A i ∈ quadrant I :=
  add_mem (sum_mem fun _ _ => mul_mem (quadrant_const (hA _))
      (add_mem (mul_mem (pinnedCosine_mem _ _) (pinnedCosine_mem _ _))
        (mul_mem (pinnedSine_mem _ _) (pinnedSine_mem _ _))))
    (sum_mem fun _ _ => mul_mem (quadrant_const (hA _))
      (add_mem (mul_mem (pinnedCosine_mem _ _) (quadrant_cosine _))
        (mul_mem (pinnedSine_mem _ _) (quadrant_sine _))))

theorem weight_relative (u v : E → I) (A : E ⊕ I → ℝ) (i : I) (y : I → Circle) :
    XY.angleWeight (charge u v) A 1 (relative i y) = Real.exp (exponent u v A i y) := by
  rw [XY.angleWeight, Fintype.sum_sum_type]
  refine congrArg Real.exp ?_
  simp only [exponent, ContinuousMap.add_apply, ContinuousMap.sum_apply, ContinuousMap.mul_apply,
    ContinuousMap.const_apply, charge_edge, charge_site, Pi.one_apply, mul_one, relative_div,
    XY.real_div, pinnedCosine_apply, pinnedSine_apply]
  refine congrArg _ (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
  change XY.re (pinned i y k * (y i)⁻¹) = _
  rw [← div_eq_mul_inv, XY.real_div]
  rfl

/-- The product of the two sines has a nonpositive mean. -/
theorem sine_integral_nonpos (u v : E → I) {A : E ⊕ I → ℝ} (hA : ∀ k, 0 ≤ A k) (i j : I) :
    (∫ x, XY.im (x i * x i) * XY.im (x j / x i) * XY.angleWeight (charge u v) A 1 x
      ∂XY.product I) ≤ 0 := by
  have hc : Continuous (fun x : I → Circle => XY.im (x i * x i) * XY.im (x j / x i) *
      XY.angleWeight (charge u v) A 1 x) :=
    ((XY.continuous_im.comp ((continuous_apply i).mul (continuous_apply i))).mul
      (XY.continuous_im.comp ((continuous_apply j).div' (continuous_apply i)))).mul
        (XY.continuous_angleWeight _ _ _)
  let G : C(I → Circle,ℝ) := ContinuousMap.const _ 2 * cosine i * sine i * pinnedSine i j *
    ⟨fun y => Real.exp (exponent u v A i y),(exponent u v A i).continuous.rexp⟩
  have hG : G ∈ quadrant I := mul_mem (mul_mem (mul_mem (mul_mem (quadrant_const zero_le_two)
    (quadrant_cosine i)) (quadrant_sine i)) (pinnedSine_mem i j))
      (quadrant_exp (exponent_mem u v hA i))
  rw [← integral_relative i hc, ← neg_nonneg, ← integral_neg]
  refine (quadrant_integral_nonneg hG).trans_eq (integral_congr_ae (ae_of_all _ fun y => ?_))
  have h1 : XY.im (relative i y i * relative i y i) = -(2 * XY.re (y i) * XY.im (y i)) := by
    rw [relative_self]
    simp only [XY.im, XY.re, Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.mul_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have h2 : XY.im (relative i y j / relative i y i) = pinnedSine i j y := by
    rw [relative_div, pinnedSine_apply]
    simp [pinned]
  dsimp only
  rw [h1, h2, weight_relative]
  change 2 * XY.re (y i) * XY.im (y i) * pinnedSine i j y * Real.exp (exponent u v A i y) = _
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane
end
