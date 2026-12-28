module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Expectation

/-! The positive physical site-to-field law and its field average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average Trail

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E] (R : Rotor V E)

/-- Read one physical path from a specified site until the first field leg. -/
def fromRadius (q : Radius V) (y : V) : Weight V →ₗ[ℝ] ℝ where
  toFun F := endAt R y (F * partition R) q / R.Z q.val
  map_add' F G := by
    rw [add_mul,map_add,ContinuousMap.add_apply,add_div]
  map_smul' c F := by
    rw [smul_mul_assoc,map_smul,ContinuousMap.smul_apply,RingHom.id_apply,
      smul_eq_mul,smul_eq_mul,mul_div_assoc]

theorem fromRadius_apply (q : Radius V) (y : V) (F : Weight V) :
    fromRadius R q y F = endAt R y (F * partition R) q / R.Z q.val := rfl

theorem fromRadius_nonneg (q : Radius V) (y : V) {F : Weight V} (hF : 0 ≤ F) :
    0 ≤ fromRadius R q y F :=
  div_nonneg (endAt_nonneg R y (mul_nonneg hF (partition_nonneg R)) q) (R.Z_pos _).le

/-- The unnormalized site-to-field law at full initial radius. -/
def fromSite (y : V) : Weight V →ₗ[ℝ] ℝ := fromRadius R full y

theorem fromSite_apply (y : V) (F : Weight V) :
    fromSite R y F = endAt R y (F * partition R) full / R.Z 1 := rfl

theorem fromSite_nonneg (y : V) {F : Weight V} (hF : 0 ≤ F) :
    0 ≤ fromSite R y F :=
  fromRadius_nonneg R full y hF

theorem fromSite_mono (y : V) : Monotone (fromSite R y) := by
  intro F G h
  rw [← sub_nonneg,← map_sub]
  exact fromSite_nonneg R y (sub_nonneg.mpr h)

theorem fromSite_one (y : V) : fromSite R y 1 = R.moment y 1 := by
  rw [fromSite_apply,one_mul,one_full,mul_div_cancel_left₀ _ (R.Z_pos 1).ne']

theorem expectation_eq (F : Weight V) :
    expectation R F = ∑ y, R.f y * fromSite R y F := by
  rw [expectation_apply,field_apply,ContinuousMap.sum_apply,Finset.mul_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [ContinuousMap.smul_apply,smul_eq_mul,half,fromSite_apply,endAt]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Mark
