module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Derivative
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Gradient

/-!
# The phase Hessian as a contact term minus a squared angular current
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}


def bend (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (x : I → Circle) : ℝ :=
  ∑ e, A e * (-(re (q e x * v e) * d e) * d e)

def kernel (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (x : I → Circle) : ℝ :=
  bend q A d v x + (slope q A d v x)^2

omit [Fintype I] in
theorem slope_deriv (q : E → Charge I) (A d : E → ℝ)
    (x : I → Circle) (t : ℝ) :
    HasDerivAt (fun s => slope q A d (turn d s) x) (bend q A d (turn d t) x) t := by
  have he (e : E) (s : ℝ) : q e x * turn d s e = Circle.exp (s * d e) * q e x :=
    mul_comm _ _
  have hd (e : E) : HasDerivAt (fun s => im (q e x * turn d s e))
      (re (q e x * turn d t e) * d e) t := by
    simp only [he]
    simpa only [one_mul, id_eq, Function.comp_def] using!
      (Stiffness.Spectator.hasDerivAt_im (q e x) (t * d e)).comp t
        ((hasDerivAt_id t).mul_const (d e))
  exact HasDerivAt.fun_sum (u := Finset.univ) fun e _ =>
    ((hd e).neg.mul_const (d e)).const_mul (A e)

omit [Fintype I] in
theorem integrand_deriv (q : E → Charge I) (A d : E → ℝ)
    (x : I → Circle) (t : ℝ) :
    HasDerivAt (fun s => slope q A d (turn d s) x * angleWeight q A (turn d s) x)
      (kernel q A d (turn d t) x * angleWeight q A (turn d t) x) t := by
  have hw := weight_deriv q A d 1 x t
  simp only [one_mul] at hw
  exact ((slope_deriv q A d x t).mul hw).congr_deriv (by unfold kernel; ring)

omit [Fintype I] in
theorem kernel_continuous (q : E → Charge I) (A d : E → ℝ) :
    Continuous (fun p : (E → Circle) × (I → Circle) =>
      kernel q A d p.1 p.2 * angleWeight q A p.1 p.2) := by
  have hu (e : E) : Continuous (fun p : (E → Circle) × (I → Circle) =>
      q e p.2 * p.1 e) :=
    ((map_continuous (q e)).comp continuous_snd).mul ((continuous_apply e).comp continuous_fst)
  have hb : Continuous (fun p : (E → Circle) × (I → Circle) => bend q A d p.1 p.2) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul
      (((continuous_re.comp (hu e)).mul continuous_const).neg.mul continuous_const)
  have hs : Continuous (fun p : (E → Circle) × (I → Circle) => slope q A d p.1 p.2) :=
    continuous_finsetSum _ fun e _ => continuous_const.mul
      ((continuous_im.comp (hu e)).neg.mul continuous_const)
  exact (hb.add (hs.pow 2)).mul ((continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_re.comp (hu e))).rexp)

def phi (q : E → Charge I) (A d : E → ℝ) (t : ℝ) : ℝ :=
  partition q A (turn d t) / partition q A 1

def velocity (q : E → Charge I) (A d : E → ℝ) (t : ℝ) : ℝ :=
  (∫ x, slope q A d (turn d t) x * angleWeight q A (turn d t) x ∂product I) /
    partition q A 1

def curvature (q : E → Charge I) (A d : E → ℝ) : ℝ :=
  - angleAverage q A 1 (kernel q A d 1)

theorem phi_zero (q : E → Charge I) (A d : E → ℝ) : phi q A d 0 = 1 := by
  rw [phi, turn_zero, div_self (XY.partition_pos _ _ _).ne']

theorem phi_neg (q : E → Charge I) (A d : E → ℝ) (t : ℝ) : phi q A d (-t) = phi q A d t := by
  have he : turn d (-t) = (turn d t)⁻¹ := by
    funext e
    rw [Pi.inv_apply, turn, turn, neg_mul, Circle.exp_neg]
  rw [phi, phi, he, LayerBridge.Twist.partition_inv]

theorem phi_deriv (q : E → Charge I) (A d : E → ℝ) (t : ℝ) :
    HasDerivAt (phi q A d) (velocity q A d t) t := by
  simpa only [one_mul] using! (partition_turn q A d 1 t).div_const (partition q A 1)

theorem velocity_zero (q : E → Charge I) (A d : E → ℝ) : velocity q A d 0 = 0 := by
  have hp := phi_deriv q A d 0
  have hd := phi_deriv q A d (-0)
  have ht : HasDerivAt (fun t => phi q A d (-t)) (velocity q A d (-0) * -1) 0 :=
    hd.comp 0 (hasDerivAt_id' (0 : ℝ)).neg
  simp only [phi_neg, neg_zero, mul_neg_one] at ht
  linarith only [hp.unique ht]

theorem velocity_deriv (q : E → Charge I) (A d : E → ℝ) :
    HasDerivAt (velocity q A d) (-curvature q A d) 0 := by
  have hc := kernel_continuous q A d
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hs (s : ℝ) := (slope_continuous q A d (turn d s)).mul (continuous_angleWeight q A (turn d s))
  have hf := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := product I)
    (F := fun s x => slope q A d (turn d s) x * angleWeight q A (turn d s) x)
    (F' := fun s x => kernel q A d (turn d s) x * angleWeight q A (turn d s) x)
    (bound := fun _ => C) (x₀ := 0) Filter.univ_mem
    (.of_forall fun s => (hs s).aestronglyMeasurable)
    ((hs 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hc.comp ((continuous_const (y := turn d 0)).prodMk continuous_id)).aestronglyMeasurable)
    (.of_forall fun x s _ => hC (turn d s,x) (Set.mem_univ _)) (integrable_const _)
    (.of_forall fun x s _ => integrand_deriv q A d x s)).2
  simpa only [curvature, neg_neg, turn_zero] using! hf.div_const (partition q A 1)


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
