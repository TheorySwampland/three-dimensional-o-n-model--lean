module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Flow.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Period.Definition
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Restriction
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Maximum

/-!
# Disjoint phase cuts compute the same susceptibility
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period

open Filter MeasureTheory
open scoped Topology

open StatisticalMechanics.PhaseDiagram StatisticalMechanics.LayerBridge
open Flow

namespace Flux


variable {I E : Type} [Fintype I] [Fintype E]
  {q p : E → XY.Charge I} {J d b : E → ℝ}

theorem smaller (h : ∀ t, phi p J b t ≤ phi q J d t) :
    curvature q J d ≤ curvature p J b := by
  by_contra! hu
  let C := curvature p J b - curvature q J d
  have hn : C < 0 := sub_neg.mpr hu
  have hd (t : ℝ) := (phi_deriv q J d t).sub (phi_deriv p J b t)
  have hk := (velocity_deriv q J d).sub (velocity_deriv p J b)
  have hs := quadratic_upper hd (by simp [velocity_zero]) hk
    (show -curvature q J d - -curvature p J b < C/2 by unfold C; linarith)
  have hp : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, ht₀⟩ := ((hs.filter_mono nhdsWithin_le_nhds).and hp).exists
  simp only [Pi.sub_apply, phi_zero, sub_self, sub_zero] at ht
  have hc : t^2*(C/2)/2 < 0 :=
    div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity)
      (div_neg_of_neg_of_pos hn (by norm_num))) (by norm_num)
  exact (not_lt_of_ge (sub_nonneg.mpr (h t))) (ht.trans_lt hc)

theorem pinned_larger [DecidableEq I] (q : E → XY.Charge I) (hJ : ∀ e, 0 ≤ J e)
    (d : E → ℝ) (S : Finset I) :
    curvature q J d ≤ curvature (fun e => Twist.cut S (q e)) J d := by
  refine smaller fun t => ?_
  have eq (v : E → Circle) : Twist.pinned S (XY.angleWeight q J v) 1 =
      XY.partition (fun e => Twist.cut S (q e)) J v := rfl
  rw [phi, phi, div_le_div_iff₀ (XY.partition_pos _ _ _) (XY.partition_pos _ _ _), mul_comm
    (XY.partition q J _), ← eq, ← eq]
  exact Twist.pinned_max S q hJ _ _

def Equivalent (q : E → XY.Charge I) (J d b : E → ℝ) : Prop :=
  ∀ v : E → Circle, ∀ t : ℝ,
    XY.partition q J (turn d t * v) = XY.partition q J (turn b t * v)

theorem Equivalent.symm (h : Equivalent q J d b) : Equivalent q J b d :=
  fun v t => (h v t).symm

theorem Equivalent.add {d' b' : E → ℝ} (h : Equivalent q J d b) (g : Equivalent q J d' b') :
    Equivalent q J (d+d') (b+b') := by
  have he (x y : E → ℝ) (t : ℝ) : turn (x+y) t = turn x t * turn y t := by
    funext e
    simp only [turn, Pi.add_apply, Pi.mul_apply, mul_add, Circle.exp_add]
  intro v t
  rw [he, he, mul_assoc, h, mul_left_comm, g, mul_left_comm, mul_assoc]

theorem Equivalent.eq (h : Equivalent q J d b) : curvature q J d = curvature q J b := by
  have he (t : ℝ) : phi q J d t = phi q J b t := by
    simpa only [phi, mul_one] using congrArg (· / XY.partition q J 1) (h 1 t)
  exact le_antisymm (smaller fun t => (he t).ge) (smaller fun t => (he t).le)

omit [Fintype I] in
theorem slope_add (q : E → XY.Charge I) (J d b : E → ℝ) (σ : I → Circle) :
    Flow.slope q J (d+b) 1 σ = Flow.slope q J d 1 σ + Flow.slope q J b 1 σ := by
  simp only [Flow.slope, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem double (q : E → XY.Charge I) (J d : E → ℝ) :
    curvature q J (d+d) = 4 * curvature q J d := by
  have he (σ : I → Circle) : kernel q J (d+d) 1 σ = 4 * kernel q J d 1 σ := by
    have hb : bend q J (d+d) 1 σ = 4 * bend q J d 1 σ := by
      rw [bend, bend, Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [Pi.add_apply]; ring
    rw [kernel, kernel, hb, slope_add]
    ring
  simp only [curvature, XY.angleAverage, he, mul_assoc, integral_const_mul]
  ring

theorem cross (h : Equivalent q J d b) (hs : ∀ e, d e * b e = 0) :
    curvature q J d = -XY.angleAverage q J 1 (fun σ =>
      Flow.slope q J d 1 σ * Flow.slope q J b 1 σ) := by
  have he (σ : I → Circle) : kernel q J (d+b) 1 σ =
      kernel q J d 1 σ + kernel q J b 1 σ +
      2*(Flow.slope q J d 1 σ * Flow.slope q J b 1 σ) := by
    have hb : bend q J (d+b) 1 σ = bend q J d 1 σ + bend q J b 1 σ := by
      simp only [bend, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases mul_eq_zero.mp (hs e) with h'|h' <;> simp [h']
    simp only [kernel, hb, slope_add]
    ring
  have hi (a : E → ℝ) :
      Integrable (fun σ => kernel q J a 1 σ * XY.angleWeight q J 1 σ) (XY.product I) :=
    ((kernel_continuous q J a).comp ((continuous_const (y := (1:E → Circle))).prodMk
      continuous_id)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have ht : Integrable (fun σ => Flow.slope q J d 1 σ * Flow.slope q J b 1 σ *
      XY.angleWeight q J 1 σ) (XY.product I) :=
    (((slope_continuous _ _ _ _).mul (slope_continuous _ _ _ _)).mul
      (XY.continuous_angleWeight _ _ _)).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm : curvature q J (d+b) = curvature q J d + curvature q J b -
      2*XY.angleAverage q J 1 (fun σ => Flow.slope q J d 1 σ * Flow.slope q J b 1 σ) := by
    simp only [curvature, XY.angleAverage, he, add_mul, mul_assoc (2:ℝ) (_*_)]
    rw [integral_add ((hi d).fun_add (hi b)) (ht.const_mul 2),
      integral_add (hi d) (hi b), integral_const_mul]
    ring
  have h₀ : Equivalent q J d d := fun _ _ => rfl
  rw [(h₀.add h.symm).eq, double, ← h.eq] at hm
  linarith only [hm]

end Flux

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Period
end
