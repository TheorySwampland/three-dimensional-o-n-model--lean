module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Moment

/-! Local time in each periodic ball is at most the duration in the
projected lattice box. The sum over centers pays for the whole path
with multiplicity at least the cube of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)


open PhaseDiagram.Threshold (Side Cube project)
open Current.Field.Trail (expectation duration time duration_nonneg time_nonneg)
open Row (ball)
open Susceptibility.Kernel (lift project_lift)

variable {P : Side} {t : ℕ}

theorem dwell_le (t : ℕ) (z : Cube P) :
    dwell (ball t) z ≤ duration (box t) (fun u => z + project P u) := by
  intro q
  have he : ball t z ⊆ (box t).image (fun u => z + project P u) := by
    intro x hx
    refine Finset.mem_image.mpr ⟨lift (x-z),PhaseDiagram.Decay.Radial.mem_box_iff.mpr
      (Row.mem_ball.mp hx),?_⟩
    rw [project_lift,add_sub_cancel]
  change dwell (ball t) z q ≤ duration _ _ q
  simp only [dwell,duration,id_eq,ContinuousMap.sum_apply]
  refine (Finset.sum_le_sum_of_subset_of_nonneg he (fun x _ _ => time_nonneg x q)).trans ?_
  exact Finset.sum_image_le_of_nonneg (f := fun x => time x q) fun x _ => time_nonneg x q

theorem sum_dwell (hp : 2*t < P.val) :
    ((t:ℝ)^3) • clock (Cube P) ≤ ∑ z, dwell (ball t) z := by
  intro q
  change (((t:ℝ)^3) • clock (Cube P)) q ≤ (∑ z, dwell (ball t) z) q
  simp only [clock,dwell,duration,id_eq,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    smul_eq_mul,Finset.mul_sum]
  unfold ball
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun x _ => ?_
  have ht := mul_le_mul_of_nonneg_right (Row.ball_lower hp x) (time_nonneg x q)
  rw [← Row.ball_centers] at ht
  refine ht.trans_eq ?_
  rw [← nsmul_eq_mul,← Finset.sum_const,Finset.sum_filter]
  simp only [Row.mem_ball]
  rfl

variable (R : Rotor (Cube P) (Cube P × Fin 3))

theorem sum_dwell_sq (hp : 2*t < P.val) :
    ((t:ℝ)^3)^2 * expectation R (clock (Cube P)^2) ≤
      expectation R ((∑ z, dwell (ball t) z)^2) := by
  rw [← smul_eq_mul,← map_smul]
  refine Current.Field.Trail.expectation_mono R fun q => ?_
  change (((t:ℝ)^3)^2 • clock (Cube P)^2) q ≤ ((∑ z, dwell (ball t) z)^2) q
  simp only [ContinuousMap.smul_apply,ContinuousMap.pow_apply,smul_eq_mul,← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (by positivity) (duration_nonneg _ _ q))
    (sum_dwell hp q) 2

theorem dwell_fourth (t : ℕ) (z : Cube P) :
    expectation R (dwell (ball t) z ^ 4) ≤
      expectation R (duration (box t) (fun u => z + project P u) ^ 4) := by
  refine Current.Field.Trail.expectation_mono R fun q => ?_
  change (dwell (ball t) z ^ 4) q ≤ (duration _ _ ^ 4) q
  rw [ContinuousMap.pow_apply,ContinuousMap.pow_apply]
  exact pow_le_pow_left₀ (duration_nonneg _ _ q) (dwell_le t z q) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
