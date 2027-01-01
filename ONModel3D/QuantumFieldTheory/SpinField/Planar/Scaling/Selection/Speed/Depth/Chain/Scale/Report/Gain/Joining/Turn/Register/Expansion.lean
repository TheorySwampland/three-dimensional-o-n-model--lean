module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Cluster.Expansion
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases

/-! The same high-order budget controls the symmetrized series
and the residual acting on nonsingleton activities. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 650000

open Filter Finset Acceleration
open scoped Classical Topology
open Network Network.Flow
open Acceleration.Support (Space)
open Acceleration.Bundle (Pair)
open Acceleration.Register (Packet size anchor constant)
open Acceleration.Cluster (Scheme Paid entry site overhead overhead_one)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {s d : ℕ} {q C L ε : ℝ}
    {κ : Type} {F : Frame κ} {u r H δ : ℝ}
    {a m : ℕ} {X Y : Finset Site} {D : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide) (h : Packet H D)

local notation "Input" => ℝ × Pair F u r

theorem coefficient_zero (q : ℝ) (Y : Finset Site) : coefficient g η q Y 0 = 0 := by
  simp only [coefficient,layer_zero,tsum_zero]

def expansion (hp : Paid F η a m H ε q) : Bundle.Expansion F u r (q^2) (Pair F u r) where
  rate := 2*q^3
  positive := sq_pos_of_pos (one_pos.trans_le hp.one)
  scale := by have := one_pos.trans_le hp.one; positivity
  terms := coefficient g η q
  bound d Y := by
    by_cases hd : d = 0
    · rw [hd,coefficient_zero,norm_zero,mul_zero,pow_zero]
      exact zero_le_one
    exact (converges g η hp Y d).2.trans (Acceleration.Cluster.double hp.one (Nat.pos_of_ne_zero hd))
  zero := coefficient_zero g η q

def tailMap (hp : Paid F η a m H ε q) : Input →L[ℝ] Bundle.Activity F u r :=
  continuousMultilinearCurryFin1 ℝ Input (Bundle.Activity F u r)
    (Bundle.assemble (tail g η q) (sq_pos_of_pos (one_pos.trans_le hp.one))
      hp.target.le (tail_bound g η hp))

theorem tailMap_norm (hp : Paid F η a m H ε q) : ‖tailMap g η hp‖ ≤ ε := by
  rw [tailMap,LinearIsometryEquiv.norm_map]
  exact Bundle.assemble_bound _ _ _ _

theorem tailMap_apply (hp : Paid F η a m H ε q) (x : Input) :
    tailMap g η hp x = Bundle.assemble (tail g η q)
      (sq_pos_of_pos (one_pos.trans_le hp.one)) hp.target.le (tail_bound g η hp)
      (fun _ => x) := by
  rw [tailMap,continuousMultilinearCurryFin1_apply]
  exact congrArg (Bundle.assemble _ _ _ _) (funext fun i => by fin_cases i; rfl)

def residual (hp : Paid F η a m H ε q) :
    Bundle.Sector F u r →L[ℝ] Bundle.Activity F u r :=
  (tailMap g η hp).comp ((ContinuousLinearMap.inr ℝ _ _).comp
    ((ContinuousLinearMap.inl ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)))

theorem residual_apply (hp : Paid F η a m H ε q) (v : Bundle.Sector F u r) :
    residual g η hp v = tailMap g η hp (0,(0,v),0) := rfl

theorem residual_bound (hp : Paid F η a m H ε q) : ‖residual g η hp‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hp.target.le fun v => ?_
  rw [residual_apply]
  refine ((tailMap g η hp).le_of_opNorm_le (tailMap_norm g η hp) _).trans_eq ?_
  simp only [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _),max_eq_left (norm_nonneg _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
