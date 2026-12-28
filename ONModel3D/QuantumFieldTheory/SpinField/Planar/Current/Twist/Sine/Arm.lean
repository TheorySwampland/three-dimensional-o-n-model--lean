module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Clock

/-! Splitting a field path at one distinguished time. The two segments
share the same residual radii. Dropping one field leg by comparison
gives a bound for the full second moment in terms of the first two
one-point harmonics. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine

open StatisticalMechanics Susceptibility.Average NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter.Large.Response (level mean_level gap)
open Current.Field Trail

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] (R : Rotor V E)

/-- A line with a second leg from its initial point to the field. -/
def arm (x y : V) : ℝ :=
  line R.base x y (endAt R x (Trail.partition R)) full / R.Z 1

theorem arm_nonneg (x y : V) : 0 ≤ arm R x y :=
  div_nonneg (line_nonneg _ (endAt_nonneg R x (partition_nonneg R)) _ _ full) (R.Z_pos 1).le

theorem arm_sum (x : V) : ∑ y, R.f y * arm R x y = 2 * R.moment x 2 := by
  have h := two_full R x
  rw [endAt,reverse] at h
  simp only [ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,
    line_symm R.base _ x] at h
  simp only [arm,← mul_div_assoc,← Finset.sum_div]
  rw [div_eq_iff (R.Z_pos 1).ne']
  have e : (∑ y, R.f y * line R.base x y (endAt R x (partition R)) full) =
      2 * ∑ y, half R y * line R.base x y (endAt R x (partition R)) full := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by unfold half; ring
  rw [e,endAt,h]
  ring

theorem one_le (x : V) :
    endAt R x (Trail.partition R) ≤ R.moment x 1 • Trail.partition R := by
  rw [endAt_one,tag_comm,← Ghost.field R x,← Bridge.Sector.residual_single]
  exact tag_le R _ _

theorem second_le (x y : V) :
    expectation R (time x * time y) ≤ 4 * R.moment y 1 * arm R x y := by
  have h := line_mono R x y (endAt_mono R x (one_le R y))
  rw [map_smul,map_smul] at h
  have he := h full
  rw [Trail.second,arm,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (R.Z_pos 1).le
  rw [mul_assoc 4]
  exact mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)

variable {h : ℝ} {L : Side}

theorem periodic_magnet (hh : 0 ≤ h) (x : Cube L) :
    (rotor L hh).moment x 1 = level (N := 2) betaChi (project L) 0 h := by
  rw [Rotor.moment_one,rotor_spin]
  exact mean_level _ _ _ _ _

theorem periodic_second_le (hh : 0 ≤ h) (x : Cube L) :
    h * expectation (rotor L hh) (time x * clock (Cube L)) ≤
      8 * level (N := 2) betaChi (project L) 0 h * gap (N := 2) betaChi (project L) 0 1 h := by
  let R := rotor L hh
  have ht (y : Cube L) : h * expectation R (time x * time y) ≤
      4 * level (N := 2) betaChi (project L) 0 h * (R.f y * arm R x y) := by
    have hs := second_le (rotor L hh) x y
    rw [periodic_magnet] at hs
    refine (mul_le_mul_of_nonneg_left hs hh).trans_eq ?_
    rw [show R.f y = h from rfl]
    unfold R
    ring
  rw [clock,duration,Finset.mul_sum,map_sum,Finset.mul_sum]
  refine (Finset.sum_le_sum (s := Finset.univ) fun y _ => ht y).trans_eq ?_
  rw [← Finset.mul_sum,arm_sum]
  unfold R
  rw [periodic_moment]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine
end
