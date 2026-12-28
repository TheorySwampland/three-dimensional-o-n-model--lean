module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Moment
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Partition

/-!
# Derivative of a real phase in a finite angle system

No restriction on the background or the signs of the perturbation
is needed for differentiating the partition function.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics PhaseDiagram XY

variable {I E : Type} [Fintype I] [Fintype E] {A : E → ℝ}

def turn (d : E → ℝ) (t : ℝ) : E → Circle := fun e => Circle.exp (t * d e)

omit [Fintype E] in
theorem turn_zero (d : E → ℝ) : turn d 0 = 1 := by funext e; simp [turn]
omit [Fintype E] in
theorem turn_add (d : E → ℝ) (s t : ℝ) : turn d (s+t) = turn d s * turn d t := by
  funext e
  rw [turn, add_mul, Circle.exp_add]
  rfl

def slope (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (x : I → Circle) : ℝ :=
  ∑ e, A e * (-(im (q e x * v e)) * d e)

omit [Fintype I] in
theorem slope_continuous (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) :
    Continuous (slope q A d v) :=
  continuous_finsetSum _ fun e _ => continuous_const.mul
    (((imagTest (q e) (v e)).continuous.neg).mul continuous_const)

omit [Fintype I] in
theorem weight_deriv (q : E → Charge I) (A d : E → ℝ) (v : E → Circle)
    (x : I → Circle) (t : ℝ) :
    HasDerivAt (fun s => angleWeight q A (v * turn d s) x)
      (slope q A d (v * turn d t) x * angleWeight q A (v * turn d t) x) t := by
  have he (e : E) (s : ℝ) :
      q e x * (v * turn d s) e = Circle.exp (s * d e) * (q e x * v e) := by
    rw [Pi.mul_apply, turn]
    ac_rfl
  have hd (e : E) : HasDerivAt (fun s => re (q e x * (v * turn d s) e))
      (-im (q e x * (v * turn d t) e) * d e) t := by
    simp only [he]
    simpa only [one_mul, id_eq, Function.comp_def] using!
      (Stiffness.Spectator.hasDerivAt_re (q e x * v e) (t * d e)).comp t
        ((hasDerivAt_id t).mul_const (d e))
  rw [mul_comm]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun e _ => (hd e).const_mul (A e)).exp

theorem partition_turn (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) (t : ℝ) :
    HasDerivAt (fun s => partition q A (v * turn d s))
      (∫ x, slope q A d (v * turn d t) x * angleWeight q A (v * turn d t) x ∂product I) t := by
  have hc : Continuous (fun p : (E → Circle) × (I → Circle) =>
      slope q A d p.1 p.2 * angleWeight q A p.1 p.2) := by
    have hu (e : E) : Continuous (fun p : (E → Circle) × (I → Circle) =>
        q e p.2 * p.1 e) :=
      ((map_continuous (q e)).comp continuous_snd).mul ((continuous_apply e).comp continuous_fst)
    exact (continuous_finsetSum _ fun e _ => continuous_const.mul
      ((continuous_im.comp (hu e)).neg.mul continuous_const)).mul
      ((continuous_finsetSum _ fun e _ =>
        continuous_const.mul (continuous_re.comp (hu e))).rexp)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := product I)
    (F := fun s => angleWeight q A (v * turn d s))
    (F' := fun s x => slope q A d (v * turn d s) x * angleWeight q A (v * turn d s) x)
    (bound := fun _ => C) (x₀ := t) Filter.univ_mem
    (.of_forall fun _ => (continuous_angleWeight _ _ _).aestronglyMeasurable)
    ((continuous_angleWeight _ _ _).integrable_of_hasCompactSupport (.of_compactSpace _))
    (((slope_continuous _ _ _ _).mul (continuous_angleWeight _ _ _)).aestronglyMeasurable)
    (.of_forall fun x s _ => hC (v * turn d s,x) (Set.mem_univ _)) (integrable_const _)
    (.of_forall fun x s _ => weight_deriv q A d v x s)).2

theorem log_deriv (q : E → Charge I) (A d : E → ℝ) (v : E → Circle) :
    HasDerivAt (fun s => Real.log (partition q A (v * turn d s)))
      (angleAverage q A v (slope q A d v)) 0 := by
  simpa only [turn_zero, mul_one] using! (partition_turn q A d v 0).log (XY.partition_pos _ _ _).ne'


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
