module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Clock

/-! A continuous terminal function may be signed. If it is bounded
above by the cube of the number of visited windows, the finite-horizon
estimate passes to the full physical path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

open Filter Current.Field
open Trail (Weight Radius)
open scoped Topology

variable {R : Rotor V E} {B S : V → Finset V} {C δ κ d : ℝ}

def Dominated (B : V → Finset V) (F : Weight V) : Prop :=
  ∀ P : Finset V, ∀ q : Radius V, Intact P q.val → F q ≤ number B P ^ 3

variable {F : Weight V} {q : V → ℝ} {P : Finset V}

def terminalWeight (R : Rotor V E) (F : Weight V) : Reading V :=
  Trail.lift (F * Trail.partition R)

theorem Dominated.stop (hf : Dominated B F) (x : V) (hq : Intact P q) :
    hold x (terminalWeight R F) q ≤ number B (insert x P) ^ 3 * hold x R.vacuumMap q := by
  rw [hold_apply,hold_apply,← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (hq.1 x)
    (((terminalWeight R F).continuous.comp
      (NonGaussian.Bridge.Sector.continuous_section q x)).intervalIntegrable _ _)
    ((continuous_const.mul (R.vacuumMap.continuous.comp
      (NonGaussian.Bridge.Sector.continuous_section q x))).intervalIntegrable _ _) ?_
  intro t ht
  have hu := hq.update ht.1 ht.2
  rw [terminalWeight,Trail.lift_apply _ hu.1 hu.2.1,ContinuousMap.mul_apply,Trail.partition_apply]
  exact mul_le_mul_of_nonneg_right (hf _ _ hu) (R.Z_pos _).le

theorem Dominated.prefix (hf : Dominated B F) (n : ℕ) (x : V) (hq : Intact P q) :
    paths R.base n (load (Trail.half R) (terminalWeight R F)) x q ≤
      value R n P x (cube B) q := by
  induction n generalizing P x q with
  | zero =>
    rw [paths_zero,value_zero]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (cube_nonneg B P y)
      (Row.endpoint_nonneg R hq.1 x y)
  | succ n ih =>
    rw [paths_succ,Pi.add_apply,ContinuousMap.add_apply,value_succ]
    refine add_le_add ?_ (Row.step_local R x hq.1 (fun y _ t ht hu =>
      ih y (hq.update ht hu)))
    rw [load,ContinuousMap.smul_apply,smul_eq_mul,Trail.half,cube,mul_comm (number B _ ^ 3),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.stop x hq) (div_nonneg (R.field x) zero_le_two)

theorem Dominated.route (hf : Dominated B F) (hc : Cover B S κ d) (he : Entry R B S C δ)
    (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : 12 * κ^3 * δ ≤ 1) (x : V) :
    Trail.endAt R x (F * Trail.partition R) Trail.full ≤ allowance κ d C * R.M x 1 := by
  have ht := Trail.paths_cut R.base (load (Trail.half R) (terminalWeight R F)) x
  have hk : (fun y => Trail.cut (load (Trail.half R) (terminalWeight R F) y)) =
      Trail.start (Trail.half R) (F * Trail.partition R) := by
    funext y
    rw [load,map_smul,← Trail.hold_cut,terminalWeight,Trail.cut_lift,Trail.start_apply]
  rw [hk] at ht
  exact le_of_tendsto' ((continuous_eval_const Trail.full).continuousAt.tendsto.comp ht) fun n =>
    (hf.prefix (R := R) (P := {x}) (q := 1) n x ⟨zero_le_one,le_rfl,fun _ _ => rfl⟩).trans
      (cube_bound hc he hκ hd hC hδ hs n x)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
