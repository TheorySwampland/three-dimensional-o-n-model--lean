module

public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Tail
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Absolute times along a field path. The compact state space records
the squared radii left at the physical sites. Its holding operators are
restrictions of the ordinary rotor primitives, including at radius zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail

open NonGaussian.Bridge StatisticalMechanics.Susceptibility.Average
open Transfer (Reading)
open Sector (continuous_section update_nonneg update_le)

abbrev Radius (V : Type) := Set.Icc (0 : V → ℝ) 1
abbrev Weight (V : Type) := C(Radius V,ℝ)

variable {V : Type}

/-- Initially all physical spins have full length. -/
def full : Radius V := ⟨1,zero_le_one,le_rfl⟩

def cut : Reading V →ₗ[ℝ] Weight V where
  toFun F := F.comp ⟨_,continuous_subtypeVal⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_apply (F : Reading V) (q : Radius V) : cut F q = F q.val := rfl

def cap : C(V → ℝ,Radius V) where
  toFun q := ⟨fun x => max 0 (min 1 (q x)),fun _ => le_max_left ..,
    fun _ => max_le zero_le_one (min_le_left ..)⟩
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun x => continuous_const.max (continuous_const.min (continuous_apply x))) _

def lift : Weight V →ₗ[ℝ] Reading V where
  toFun F := F.comp cap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem cut_lift (F : Weight V) : cut (lift F) = F := by
  ext q
  change F (cap q.val) = F q
  exact congrArg F (Subtype.ext (funext fun x =>
    (congrArg (max (0:ℝ)) (min_eq_right (q.property.2 x))).trans (max_eq_right (q.property.1 x))))

theorem lift_apply (F : Weight V) {q : V → ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    lift F q = F ⟨q,hq,hu⟩ := congrArg (fun K : Weight V => K ⟨q,hq,hu⟩) (cut_lift F)

def radius (x : V) : Weight V := ⟨fun q => q.val x,(continuous_apply x).comp continuous_subtypeVal⟩

variable [DecidableEq V]

/-- Hold at one vertex before jumping or terminating. -/
def hold (x : V) : Weight V →ₗ[ℝ] Weight V := cut.comp ((Transfer.hold x).comp lift)

theorem hold_cut (x : V) (F : Reading V) : hold x (cut F) = cut (Transfer.hold x F) := by
  ext q
  change Transfer.hold x (lift (cut F)) q.val = Transfer.hold x F q.val
  rw [Transfer.hold_apply,Transfer.hold_apply]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [Set.uIcc_of_le (show 0 ≤ q.val x from q.property.1 x)] at ht
  rw [lift_apply _ (update_nonneg q.property.1 x ht.1) ((update_le _ x ht.2).trans q.property.2)]
  rfl

theorem hold_comm (x y : V) (F : Weight V) : hold x (hold y F) = hold y (hold x F) := by
  rw [← cut_lift F,hold_cut,hold_cut,hold_cut,hold_cut,Transfer.hold_comm]

theorem hold_mono (x : V) {F G : Weight V} (hle : F ≤ G) : hold x F ≤ hold x G := by
  intro q
  exact Transfer.hold_mono x q.property.1 (F := lift F) (G := lift G)
    (fun r _ _ => hle (cap r))

theorem hold_nonneg (x : V) {F : Weight V} (hf : 0 ≤ F) : 0 ≤ hold x F :=
  (map_zero (hold x)).ge.trans (hold_mono x hf)

private theorem hold_twice (x : V) (F : Reading V) :
    Transfer.hold x (Transfer.hold x F) =
      (⟨fun q => q x, continuous_apply x⟩ : Reading V) * Transfer.hold x F -
        Transfer.hold x ((⟨fun q => q x, continuous_apply x⟩ : Reading V) * F) := by
  ext q
  let f (t : ℝ) := F (Function.update q x t)
  have hf : Continuous f := F.continuous.comp (continuous_section _ _)
  have hd (t : ℝ) : HasDerivAt (fun s => ∫ r in (0:ℝ)..s, f r) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable 0 t)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have he := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t => t) (u' := fun _ => (1:ℝ)) (v' := f)
    (fun t _ => hasDerivAt_id' t) (fun t _ => hd t)
    (continuous_const.intervalIntegrable 0 (q x)) (hf.intervalIntegrable 0 (q x))
  simp only [zero_mul,sub_zero,one_mul] at he
  simp only [Transfer.hold_apply,Function.update_self,Function.update_idem,
    ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.coe_mk]
  unfold f at he
  linarith only [he]

/-- Moving a radius factor through a holding interval marks a visit.
At a repeated site the extra integral is the exact time lost there. -/
theorem mark_hold (x y : V) (F : Weight V) :
    radius x * hold y F - hold y (radius x * F) =
      if x = y then hold y (hold y F) else 0 := by
  let R : Reading V := ⟨fun q => q x,continuous_apply x⟩
  let G := lift F
  have hr : radius x = cut R := rfl
  have hf : F = cut G := (cut_lift _).symm
  rw [hr,hf,hold_cut,show cut R * cut G = cut (R * G) from rfl,hold_cut]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,hold_cut,hold_twice]
    rfl
  rw [ite_eq_right h,sub_eq_zero]
  ext q
  simp only [cut_apply,Transfer.hold_apply,ContinuousMap.mul_apply,R,ContinuousMap.coe_mk,
    Function.update_of_ne h,intervalIntegral.integral_const_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail
end
