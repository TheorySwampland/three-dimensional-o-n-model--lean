module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Charge.Translation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Dilation and the three special conformal fields in an arbitrary
translated chart. The Taylor coefficients are exact on the lattice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Selection.Speed (spacing)
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (compact_axisDerivative tsupport_axisDerivative_subset)
open Insertion (Frame kernel kernel_smooth kernel_compact kernel_zero PositiveSource Pricing expense)
open scoped Topology ContDiff

variable {F : Frame} {ρ B C K : ℝ} {x y : Point 2} {i : Fin 3}
    {z : Site} {D : Finset Site}
open Selection.Observation.Estimate.Single (spin)
open Insertion (Rate rate)
open Equator.Window.Ramp.Budget.Plan.Scale (State leg leg_pos)
variable {ν : State} {u M : ℝ} {n : ℕ} {f : Point 2 → ℝ}

open Price (Paid)
open Frame (transferCost transferCost_pos)
open Selection.Observation.Estimate.Discrete (Raw vector tensor diff)
open Rigid.Special.Source.Flux (speed)
open Rigid.Special.Source.Insertion (point_bounded)

variable {P : Pricing F.ν B} {d r v L H b : ℝ} {U : Raw} {X : Observable}
    {c : Costs F.ν} {j : Fin 3}

structure Velocity where
  i : Fin 3
  offset : Point 2
  scale : ℝ
  bend : ℝ

namespace Velocity

def quadratic (i : Fin 3) (x : Point 2) (j : Fin 3) :=
  2*x i*x j - if i = j then ∑ k, x k ^ 2 else 0

def value (a : Velocity) (x : Point 2) (j : Fin 3) :=
  a.offset j + a.scale*x j + a.bend*quadratic a.i x j

def weight (a : Velocity) (x : Point 2) := a.scale + a.bend*(2*x a.i)

def turn (a : Velocity) (x : Point 2) (j : Fin 3) := a.bend*(2*x j)

def field (a : Velocity) (F : Frame) (x : Point 2) (j : Fin 3) (z : Site) :=
  a.value (x + F.position z) j

theorem square (x y : Point 2) :
    ∑ k, (x k + y k)^2 = ∑ k, x k^2 + ∑ k, 2*x k*y k + ∑ k, y k^2 := by
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem angle (a : Velocity) (F : Frame) (x : Point 2) (j : Fin 3) (z : Site) :
    ∑ k, a.turn x k * angular F a.i k j z =
      a.bend*(2*x j*F.position z a.i - if a.i = j then ∑ k, 2*x k*F.position z k else 0) := by
  simp only [turn,angular,row,mul_sub,Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · simp only [ite_true]
    by_cases h : a.i = j
    · simp only [h,ite_true]
      rw [show ∑ k, a.bend * (2*x k) * F.position z k =
        a.bend * ∑ k, 2*x k*F.position z k by simp only [Finset.mul_sum,mul_assoc]]
      ring
    simp only [Ne.symm h,h,ite_false,mul_zero,Finset.sum_const_zero,sub_zero]
    ring
  intro k _ hk
  simp [Ne.symm hk]

theorem expand (a : Velocity) (F : Frame) (x : Point 2) :
    a.field F x = (∑ j, a.value x j • unitSpeed j) +
      a.weight x • Count.dilation (exp F.t) +
      (∑ j, a.turn x j • angular F a.i j) + a.bend • speed F a.i := by
  funext j z
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,angle]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
  · change a.value (x+F.position z) j = _ + a.weight x * F.position z j + _ + _
    simp only [value,quadratic,Pi.add_apply,square,weight,speed,unitSpeed,ite_true]
    split <;> ring
  intro k _ hk
  simp [unitSpeed,Ne.symm hk]

end Velocity

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport
end
