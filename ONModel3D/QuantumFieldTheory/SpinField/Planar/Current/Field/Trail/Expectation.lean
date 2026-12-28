module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Ghost

/-! The unnormalized law of an ordered path between two physical field
ends. Its total mass is the field work on the graph. The same functional
computes all the time moments without a separate path selection for
different marked sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average
open Rotor (extend extend_one)
open Sector (residual residual_mono residual_pair tagged_eq)

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

omit [DecidableEq V] in
theorem tag_full (p n : Option V → ℕ) :
    tag R p n full = R.Z 1 * residual R.graph 1 p n := by
  rw [tag_apply,tagged_eq]
  change R.Z 1 * residual R.graph (extend 1) p n = _
  rw [extend_one]

omit [DecidableEq V] in
theorem tag_le (p n : Option V → ℕ) :
    tag R p n ≤ residual R.graph 1 p n • partition R := by
  intro q
  change tag R p n q ≤ (residual R.graph 1 p n • partition R) q
  rw [tag_apply,tagged_eq,ContinuousMap.smul_apply,smul_eq_mul,mul_comm _ (partition R q),
    partition_apply]
  have ht : extend q.val ≤ 1 := (Rotor.extend_mono q.property.2).trans_eq extend_one
  exact mul_le_mul_of_nonneg_left (residual_mono R.graph ht p n) (R.Z_pos _).le

theorem endAt_nonneg (x : V) {F : Weight V} (hF : 0 ≤ F) : 0 ≤ endAt R x F :=
  route_nonneg R.base (half_nonneg R) hF x

theorem endAt_mono (x : V) : Monotone (endAt R x) := by
  intro F G h
  rw [← sub_nonneg,← map_sub]
  exact endAt_nonneg R x (sub_nonneg.mpr h)

theorem one_full (x : V) :
    endAt R x (partition R) full = R.Z 1 * R.moment x 1 := by
  rw [endAt_one,tag_full,token,token,Sector.residual_comm,Sector.residual_single,Ghost.field]

theorem two_full (x : V) :
    endAt R x (endAt R x (partition R)) full = R.Z 1 * R.moment x 2 := by
  rw [endAt_two,tag_full,token,token, residual_pair _ zero_le_one,Ghost.double]

theorem two_upper (x : V) :
    endAt R x (endAt R x (partition R)) ≤ R.moment x 2 • partition R := by
  rw [endAt_two,← Ghost.double,← residual_pair _ zero_le_one]
  exact tag_le R _ _

def expectation : Weight V →ₗ[ℝ] ℝ where
  toFun F := 2 * field R.base (half R) (F * partition R) full / R.Z 1
  map_add' F G := by
    rw [add_mul,map_add,ContinuousMap.add_apply,mul_add,add_div]
  map_smul' c F := by
    simp only [smul_mul_assoc,map_smul,ContinuousMap.smul_apply,RingHom.id_apply,smul_eq_mul]
    ring

theorem expectation_apply (F : Weight V) :
    expectation R F = 2 * field R.base (half R) (F * partition R) full / R.Z 1 := rfl

theorem expectation_nonneg {F : Weight V} (hF : 0 ≤ F) : 0 ≤ expectation R F := by
  rw [expectation_apply]
  exact div_nonneg (mul_nonneg zero_le_two
    (field_nonneg R.base (half R) (half_nonneg R)
      (mul_nonneg hF (partition_nonneg R)) full)) (R.Z_pos 1).le

theorem expectation_mono : Monotone (expectation R) := by
  intro F G h
  rw [← sub_nonneg,← map_sub]
  exact expectation_nonneg R (sub_nonneg.mpr h)

theorem total : expectation R 1 = ∑ y, R.f y * R.moment y 1 := by
  rw [expectation_apply,one_mul,field_apply,ContinuousMap.sum_apply,Finset.mul_sum,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ContinuousMap.smul_apply,smul_eq_mul]
  change 2 * (R.f y / 2 * endAt R y (partition R) full) / R.Z 1 = _
  rw [one_full]
  have hz := R.Z_pos 1
  field_simp

theorem first (x : V) : expectation R (time x) = 2 * R.moment x 2 := by
  rw [expectation_apply,one_time,ContinuousMap.add_apply,ContinuousMap.mul_apply,
    show time x full = 0 from sub_self _,zero_mul,zero_add]
  change 2 * endAt R x (endAt R x (partition R)) full / R.Z 1 = _
  rw [two_full]
  have hz := R.Z_pos 1
  field_simp

theorem second (x y : V) :
    expectation R (time x * time y) =
      4 * line R.base x y (endAt R x (endAt R y (partition R))) full / R.Z 1 := by
  rw [expectation_apply,mul_assoc,two_times,← mul_assoc,show (2:ℝ)*2 = 4 by norm_num]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
