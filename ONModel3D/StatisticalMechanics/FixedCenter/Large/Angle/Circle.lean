module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle.Modulus
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Average
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! The angles of a plane at fixed lengths form a circle graph with
nonnegative couplings. A real tilt by the current is at most Gaussian,
uniform-phase-diagram/center/angle.md, lines 96–101, and predict.md, lines 31–38. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle

open MeasureTheory PhaseDiagram LeeYang
open LayerBridge.Capacity (exchange)
open LayerBridge.Twist (graphWeight continuous_graphWeight graphWeight_pos graphWeight_eq edgeCharge)
open QuantumFieldTheory.SpinField.Critical.Charge
open scoped InnerProductSpace ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {I E : Type}

/-- The length of the projection to the plane. -/
def length (i j : Fin N) (s : Spin N) : ℝ := ‖planar i j s.val‖

/-- The angle of the projection to the plane. -/
def phase (i j : Fin N) (s : Spin N) : Circle := Circle.exp (Complex.arg (planar i j s.val))

theorem length_nonneg (s : Spin N) : 0 ≤ length i j s := norm_nonneg _

theorem length_le (h : i ≠ j) (s : Spin N) : length i j s ≤ 1 := norm_planar_le h s

theorem planar_eq (s : Spin N) :
    planar i j s.val = (length i j s : ℂ) * (phase i j s).val := by
  rw [length, phase, Circle.coe_exp]
  exact (Complex.norm_mul_exp_arg_mul_I _).symm

/-- Rotate each spin to a prescribed angle. -/
def aim (h : i ≠ j) (σ : I → Spin N) (z : I → Circle) : I → Spin N :=
  turn h (fun x => z x * (phase i j (σ x))⁻¹) σ

theorem planar_aim (h : i ≠ j) (σ : I → Spin N) (z : I → Circle) (x : I) :
    planar i j (aim h σ z x).val = (length i j (σ x) : ℂ) * (z x).val := by
  rw [aim, turn, planar_turnSpin, planar_eq, Circle.coe_mul]
  have hc : ((phase i j (σ x))⁻¹ : Circle).val * (phase i j (σ x)).val = 1 := by
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  linear_combination (z x).val * (length i j (σ x) : ℂ) * hc

theorem contact_aim (h : i ≠ j) (σ : I → Spin N) (z : I → Circle) (x y : I) :
    contact i j (aim h σ z x) (aim h σ z y) =
      length i j (σ x) * length i j (σ y) * XY.re (z x / z y) := by
  rw [contact_eq, planar_aim, planar_aim, map_mul, Complex.conj_ofReal, XY.re, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul]

theorem wedge_aim (h : i ≠ j) (σ : I → Spin N) (z : I → Circle) (x y : I) :
    wedge i j (aim h σ z x) (aim h σ z y) =
      -(length i j (σ x) * length i j (σ y) * XY.im (z x / z y)) := by
  rw [wedge_eq, planar_aim, planar_aim, map_mul, Complex.conj_ofReal, XY.im, div_eq_mul_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj, mul_mul_mul_comm, ← Complex.ofReal_mul,
    Complex.im_ofReal_mul]
  have hc : (conj (z x).val * (z y).val).im = -((z x).val * conj (z y).val).im := by
    simp
    ring
  rw [hc]
  ring

theorem inner_eq_contact (h : i ≠ j) (s t : Spin N) :
    ⟪s.val, t.val⟫_ℝ = ⟪(spinProj i j s).val, (spinProj i j t).val⟫_ℝ + contact i j s t := by
  rw [inner_split h, contact_eq]
  rfl

variable [Fintype E] (u v : E → I) (J : E → ℝ)

/-- The couplings of the angles at fixed lengths. -/
def strength (i j : Fin N) (σ : I → Spin N) (e : E) : ℝ :=
  J e * (length i j (σ (u e)) * length i j (σ (v e)))

variable {J}

omit [Fintype E] in
theorem strength_nonneg (hJ : ∀ e, 0 ≤ J e) (σ : I → Spin N) : 0 ≤ strength u v J i j σ :=
  fun e => mul_nonneg (hJ e) (mul_nonneg (length_nonneg _) (length_nonneg _))

omit [Fintype E] in
theorem strength_le (h : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (σ : I → Spin N) (e : E) :
    strength u v J i j σ e ≤ J e :=
  mul_le_of_le_one_right (hJ e)
    ((mul_le_mul (length_le h _) (length_le h _) (length_nonneg _) zero_le_one).trans_eq (one_mul 1))

theorem exp_exchange_aim (h : i ≠ j) (σ : I → Spin N) (z : I → Circle) :
    Real.exp (exchange u v J (aim h σ z)) =
      Real.exp (∑ e, J e * ⟪(spinProj i j (σ (u e))).val, (spinProj i j (σ (v e))).val⟫_ℝ) *
        graphWeight u v (strength u v J i j σ) z := by
  have hs (x : I) : spinProj i j (aim h σ z x) = spinProj i j (σ x) :=
    Subtype.ext (transverse_turnSpin h _ _)
  rw [graphWeight, ← Real.exp_add, exchange, ← Finset.sum_add_distrib]
  refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
  rw [inner_eq_contact h, hs, hs, contact_aim, strength]
  ring

variable [Fintype I]

/-- The conditional average over all angles is the average of the circle graph. -/
theorem cond_all_eq (h : i ≠ j) (F : (I → Spin N) → ℝ) (σ : I → Spin N) :
    cond h id (exchange u v J) F σ =
      LayerBridge.Twist.average (graphWeight u v (strength u v J i j σ)) (fun z => F (aim h σ z)) := by
  have hm (y : I → Circle) : move h id y σ = aim h σ (fun x => y x * phase i j (σ x)) := by
    simp only [move, aim, mul_inv_cancel_right]
    congr 1
    exact funext fun x => Function.injective_id.extend_apply _ _ x
  have hi (G : (I → Circle) → ℝ) :
      (∫ y, G (fun x => y x * phase i j (σ x)) ∂XY.product I) = ∫ y, G y ∂XY.product I := by
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun y => ?_))
      (integral_mul_left_eq_self (μ := XY.product I) G (fun x => phase i j (σ x)))
    exact congrArg G (funext fun x => mul_comm _ _)
  let c := Real.exp (∑ e, J e * ⟪(spinProj i j (σ (u e))).val, (spinProj i j (σ (v e))).val⟫_ℝ)
  have hc : c ≠ 0 := (Real.exp_pos _).ne'
  rw [cond, average, mass, LayerBridge.Twist.average]
  simp only [hm, smul_eq_mul]
  rw [hi fun z => Real.exp (exchange u v J (aim h σ z)),
    hi fun z => Real.exp (exchange u v J (aim h σ z)) * F (aim h σ z)]
  simp only [exp_exchange_aim, mul_assoc]
  rw [integral_const_mul, integral_const_mul, mul_inv, mul_mul_mul_comm, inv_mul_cancel₀ hc,
    one_mul, div_eq_inv_mul]
  refine congrArg _ (integral_congr_ae (ae_of_all _ fun z => mul_comm _ _))

omit [Fintype I] in
/-- The unit complex number whose real product gives a tilt by the sine. -/
theorem exists_tilt (x : ℝ) : ∃ φ : Circle, ∀ z : Circle,
    XY.re z + x * XY.im z = Real.sqrt (1 + x^2) * XY.re (z * φ) := by
  let c : ℂ := 1 - x * Complex.I
  have hn : ‖c‖ = Real.sqrt (1 + x^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [c]
    ring
  refine ⟨Circle.exp (Complex.arg c), fun z => ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I c
  rw [← hn, XY.re, XY.re, XY.im, Circle.coe_mul, Circle.coe_exp, ← Complex.re_ofReal_mul,
    mul_left_comm, h]
  simp [c]
  ring

/-- The Gaussian bound for a real tilt by the current of a circle graph. -/
theorem integral_tilt_le {A : E → ℝ} (hA : ∀ e, 0 ≤ A e) (x : E → ℝ) :
    (∫ z, graphWeight u v A z * Real.exp (∑ e, A e * x e * XY.im (z (u e) / z (v e))) ∂XY.product I) ≤
      Real.exp (∑ e, A e * x e ^ 2 / 2) * ∫ z, graphWeight u v A z ∂XY.product I := by
  choose φ hφ using exists_tilt
  let A' (e : E) := A e * Real.sqrt (1 + x e ^ 2)
  have hA' (e : E) : 0 ≤ A' e := mul_nonneg (hA e) (Real.sqrt_nonneg _)
  have h1 (z : I → Circle) : graphWeight u v A z *
      Real.exp (∑ e, A e * x e * XY.im (z (u e) / z (v e))) =
        XY.angleWeight (edgeCharge u v) A' (fun e => φ (x e)) z := by
    rw [graphWeight, ← Real.exp_add, ← Finset.sum_add_distrib, XY.angleWeight]
    refine congrArg Real.exp (Finset.sum_congr rfl fun e _ => ?_)
    rw [LayerBridge.Twist.edgeCharge_apply, mul_assoc (A e), ← mul_add, hφ, mul_assoc]
  simp only [h1]
  refine (LayerBridge.Twist.partition_le (edgeCharge u v) hA' (fun e => φ (x e))).trans ?_
  rw [XY.partition, ← integral_const_mul]
  have hi {F : (I → Circle) → ℝ} (hF : Continuous F) : Integrable F (XY.product I) :=
    hF.integrable_of_hasCompactSupport (.of_compactSpace _)
  refine integral_mono (hi (XY.continuous_angleWeight _ _ _))
    (hi (continuous_const.mul (continuous_graphWeight u v A))) fun z => ?_
  dsimp only
  rw [graphWeight, ← Real.exp_add, ← Finset.sum_add_distrib, XY.angleWeight]
  refine Real.exp_le_exp.mpr (Finset.sum_le_sum fun e _ => ?_)
  rw [Pi.one_apply, mul_one, LayerBridge.Twist.edgeCharge_apply]
  have hr : XY.re (z (u e) / z (v e)) ≤ 1 :=
    ((Complex.re_le_norm _).trans_eq (Circle.norm_coe _))
  have hs1 : 1 ≤ Real.sqrt (1 + x e ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg (x e)])
  have hs2 : Real.sqrt (1 + x e ^ 2) ≤ 1 + x e ^ 2 / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg (x e ^ 2)]
  have h3 : (Real.sqrt (1 + x e ^ 2) - 1) * XY.re (z (u e) / z (v e)) ≤ x e ^ 2 / 2 :=
    (mul_le_of_le_one_right (by linarith) hr).trans (by linarith)
  have h4 := mul_le_mul_of_nonneg_left h3 (hA e)
  calc A' e * XY.re (z (u e) / z (v e)) = A e * ((Real.sqrt (1 + x e ^ 2) - 1) *
        XY.re (z (u e) / z (v e))) + A e * XY.re (z (u e) / z (v e)) := by simp only [A']; ring
    _ ≤ _ := by linarith

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Angle
end
