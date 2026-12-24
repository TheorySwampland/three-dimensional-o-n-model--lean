module

public import ONModel3D.StatisticalMechanics.Stiffness.Plane.Fold
import ONModel3D.StatisticalMechanics.PhaseDiagram.Infrared.Variation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Rotate the two sides of the mirror by opposite angles. Integration by
parts sums the current over all edges through the mirror and leaves one
half of a two-point function between a site and a reflected site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum

open Filter MeasureTheory PhaseDiagram XY
open QuantumFieldTheory.SpinField.NonGaussian.Bridge (Graph)
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Position
open PhaseDiagram.Infrared (hasDerivAt_integral_compact)

variable {I E : Type} {F : Fold I} {u v : I}

/-- The cosine of the angle from `y` to `x`. -/
def cosine (x y : I) (z : I → Circle) : ℝ := re (z x / z y)

theorem cosine_swap (x y : I) (z : I → Circle) : cosine y x z = cosine x y z := by
  simp only [cosine, ← inv_div (z x) (z y), re, Circle.coe_inv_eq_conj, Complex.conj_re]

theorem continuous_cosine (x y : I) : Continuous (cosine x y) :=
  continuous_re.comp ((continuous_apply x).div' (continuous_apply y))

variable (F) in
/-- Rotate the near side by `t` and the far side by `-t`. -/
def turn (t : ℝ) (z : I → Circle) : I → Circle := fun x => Circle.exp (side F x * t) * z x

theorem turn_ratio (t : ℝ) (z : I → Circle) (x y : I) :
    turn F t z x / turn F t z y = Circle.exp ((side F x - side F y) * t) * (z x / z y) := by
  rw [turn, turn, mul_div_mul_comm, sub_mul, Circle.exp_sub]

theorem turn_zero (z : I → Circle) : turn F 0 z = z := by
  funext x
  rw [turn, mul_zero, Circle.exp_zero, one_mul]

theorem continuous_turn : Continuous (Function.uncurry (turn F)) :=
  continuous_pi fun x => (Circle.exp.continuous.comp (continuous_const.mul continuous_fst)).mul
    ((continuous_apply x).comp continuous_snd)

private theorem re_exp (s : ℝ) : re (Circle.exp s) = Real.cos s := by
  rw [re, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

private theorem im_exp (s : ℝ) : im (Circle.exp s) = Real.sin s := by
  rw [im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

private theorem im_mul (a b : Circle) : im (a * b) = re a * im b + im a * re b :=
  Complex.mul_im _ _

theorem hasDerivAt_cosine (x y : I) (t : ℝ) (z : I → Circle) :
    HasDerivAt (fun r => cosine x y (turn F r z))
      (-((side F x - side F y) * slip x y (turn F t z))) t := by
  have ha := (hasDerivAt_id t).const_mul (side F x - side F y)
  simp only [cosine, slip, turn_ratio, real_mul, im_mul, re_exp, im_exp]
  refine ((ha.cos.mul_const _).sub (ha.sin.mul_const _)).congr_deriv ?_
  simp only [id]
  ring

theorem hasDerivAt_slip (x y : I) (t : ℝ) (z : I → Circle) :
    HasDerivAt (fun r => slip x y (turn F r z))
      ((side F x - side F y) * cosine x y (turn F t z)) t := by
  have ha := (hasDerivAt_id t).const_mul (side F x - side F y)
  simp only [cosine, slip, turn_ratio, real_mul, im_mul, re_exp, im_exp]
  refine ((ha.cos.mul_const _).add (ha.sin.mul_const _)).congr_deriv ?_
  simp only [id]
  ring

theorem side_near (h : F.level u ≤ 0) : side F u = 1 := ite_eq_left h

theorem side_far (hf : ∀ x, F.level x ≠ 0) (h : F.level u ≤ 0) : side F (F.mirror u) = -1 := by
  have h0 := hf u
  exact ite_eq_right (by rw [F.flip]; omega)

theorem hasDerivAt_mixed (hf : ∀ x, F.level x ≠ 0) (hu : F.level u ≤ 0) (hv : F.level v ≤ 0)
    (t : ℝ) (z : I → Circle) :
    HasDerivAt (fun r => mixed F u v (turn F r z))
      ((cosine v (F.mirror u) (turn F t z) + cosine (F.mirror v) u (turn F t z)) / 2) t := by
  refine ((((hasDerivAt_slip v (F.mirror u) t z).add (hasDerivAt_slip v u t z)).sub
    (hasDerivAt_slip (F.mirror v) u t z)).sub
    (hasDerivAt_slip (F.mirror v) (F.mirror u) t z)).div_const 4 |>.congr_deriv ?_
  rw [side_near hu, side_near hv, side_far hf hu, side_far hf hv]
  ring

variable [Fintype E] (g : Graph I E)

theorem continuous_energy : Continuous (Fold.energy g) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cosine _ _)

theorem hasDerivAt_energy (t : ℝ) (z : I → Circle) :
    HasDerivAt (fun r => Fold.energy g (turn F r z))
      (-(2 * ∑ e, g.coupling e * flux F g e (turn F t z))) t := by
  refine (HasDerivAt.fun_sum fun e _ =>
    (hasDerivAt_cosine (F := F) (g.left e) (g.right e) t z).const_mul (g.coupling e)).congr_deriv ?_
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [flux]
  ring

variable [Fintype I]

theorem integral_turn (t : ℝ) (f : (I → Circle) → ℝ) :
    (∫ z, f (turn F t z) ∂product I) = ∫ z, f z ∂product I :=
  integral_mul_left_eq_self (μ := product I) f fun x => Circle.exp (side F x * t)

theorem integrable_product {f : (I → Circle) → ℝ} (hf : Continuous f) :
    Integrable f (product I) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- The derivative of the rotated integral at zero angle vanishes. -/
theorem integral_flux (hf : ∀ x, F.level x ≠ 0) (hu : F.level u ≤ 0) (hv : F.level v ≤ 0) :
    2 * ∑ e, g.coupling e * (∫ z, flux F g e z * mixed F u v z *
      angleWeight g.charge g.coupling 1 z ∂product I) =
    ∫ z, (cosine v (F.mirror u) z + cosine (F.mirror v) u z) / 2 *
      angleWeight g.charge g.coupling 1 z ∂product I := by
  let M := mixed F u v
  let C (z : I → Circle) := (cosine v (F.mirror u) z + cosine (F.mirror v) u z) / 2
  let W (z : I → Circle) := Real.exp (Fold.energy g z)
  let D (z : I → Circle) := 2 * ∑ e, g.coupling e * flux F g e z
  have hM : Continuous M := continuous_mixed F u v
  have hC : Continuous C := ((continuous_cosine _ _).add (continuous_cosine _ _)).div_const 2
  have hW : Continuous W := (continuous_energy g).rexp
  have hD : Continuous D := continuous_const.mul
    (continuous_finsetSum _ fun e _ => continuous_const.mul (continuous_flux F g e))
  have hB : Continuous fun z => C z * W z - D z * M z * W z :=
    (hC.mul hW).sub ((hD.mul hM).mul hW)
  have ht := hasDerivAt_integral_compact (μ := product I)
    (fun t z => M (turn F t z) * W (turn F t z))
    (fun t z => C (turn F t z) * W (turn F t z) -
      D (turn F t z) * M (turn F t z) * W (turn F t z))
    (fun t => (hM.mul hW).comp (continuous_turn.comp (continuous_const.prodMk continuous_id)))
    (hB.comp continuous_turn) (fun t z => by
      refine ((hasDerivAt_mixed hf hu hv t z).mul
        (hasDerivAt_energy (F := F) g t z).exp).congr_deriv ?_
      dsimp only [C, W, D, M]
      ring) 0
  have hz := ht.unique ((hasDerivAt_const (0 : ℝ) (∫ z, M z * W z ∂product I)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => integral_turn t fun z => M z * W z))
  simp only [turn_zero] at hz
  have hz' := sub_eq_zero.mp ((integral_sub (integrable_product (hC.mul hW))
    (integrable_product ((hD.mul hM).mul hW))).symm.trans hz)
  simp only [Fold.angleWeight_eq]
  have he (z : I → Circle) : D z * M z * W z =
      2 * ∑ e, g.coupling e * (flux F g e z * M z * W z) := by
    dsimp only [D]
    rw [mul_assoc, mul_assoc, Finset.sum_mul]
    exact congrArg (2 * ·) (Finset.sum_congr rfl fun e _ => by ring)
  refine Eq.trans ?_ ((integral_congr_ae (ae_of_all _ he)).symm.trans hz'.symm)
  have hi (e : E) : Integrable (fun z => g.coupling e * (flux F g e z * M z * W z)) (product I) :=
    (integrable_product (((continuous_flux F g e).mul hM).mul hW)).const_mul _
  rw [integral_const_mul, integral_finsetSum _ fun e _ => hi e]
  exact congrArg (2 * ·) (Finset.sum_congr rfl fun e _ => (integral_const_mul _ _).symm)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.PlaneSum
end
