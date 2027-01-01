module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Transport.Ward.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Reference.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The logarithmic contact factor and its first variation have
bounds independent of the time and the length of the leg. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward

open Critical NonGaussian Filter MeasureTheory StatisticalMechanics Real Set
open Stress.Fixed
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Insertion (Frame PositiveSource CompactSource cut cut_mem cut_one cut_zero)
open Rigid.Special.Source.Insertion (bulk cov)
open scoped Topology

variable {F : Frame} {a : Velocity} {x y o : Point 2} {i : Fin 3}
    {f ω : Point 2 → ℝ} {B L D u v r M K H : ℝ}

open Equator.Quiet.Profile.Price (Paid)
open QFTInfra.LatticeMaximalCorrelation (shift_sub)
open Selection.Observation.Estimate.Discrete (Raw)
open Equator.Window.Ramp.Budget.Plan.Scale (State)
open Rigid.Special.Source.Insertion (point_bounded)

variable {ν : State} {c : Costs F.ν}
    {U : Raw} {z : Site} {d b e A : ℝ} {X Y : Observable}

open Rigid.Special.Source.Insertion (codim_hasDerivAt drift)
open Rigid.Special.Source.Reference (test_bump)

structure Slope (ν : State) (C : ℝ) : Prop where
  positive : 0 < C
  bound : ∀ t, |codim ν t| ≤ C
  move : ∀ t s, |codim ν t - codim ν s| ≤ C * |t-s|

theorem slope (hν : IsFreeBoundaryState betaChi ν) : ∃ C, Slope ν C := by
  obtain ⟨H,hH,hh⟩ := Rigid.Special.Source.Lattice.codim_bound hν
  obtain ⟨J,hJ,h⟩ := Equator.Quiet.Profile.smooth_zero hν
  let C := J * ∫ v, |deriv (deriv bump) v|
  have hC : 0 ≤ C := mul_nonneg hJ.le (integral_nonneg fun _ => abs_nonneg _)
  have hd (t : ℝ) : ‖Rigid.Special.Source.Insertion.drift ν t‖ ≤ H+C := by
    have hu := test_bump.derivative.derivative
    have he : |Equator.Quiet.Profile.smooth ν (deriv (deriv bump)) t| ≤ C :=
      h hu.regular.continuous hu.compact hu.support test_bump.derivative.zero t
    rw [Real.norm_eq_abs,Rigid.Special.Source.Insertion.drift,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [he,hH,hC]
  refine ⟨H+C,by positivity,fun t => (hh t).trans (le_add_of_nonneg_right hC),fun t s => ?_⟩
  have he := (convex_univ (𝕜 := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (codim_hasDerivAt hν x).hasDerivWithinAt) (fun x _ => hd x)
    (mem_univ s) (mem_univ t)
  simpa only [Real.norm_eq_abs] using he

def counter (F : Frame) (u : ℝ) (ω : Point 2 → ℝ) (x : Point 2) :=
  F.count u - (3 - codim F.ν (F.t + ω x))

theorem counter_le (h : Slope F.ν H) (hc : |F.count u| ≤ L) (ω : Point 2 → ℝ) (x : Point 2) :
    |counter F u ω x| ≤ L+(3+H) := by
  refine (abs_sub ..).trans (add_le_add hc ((abs_sub ..).trans ?_))
  rw [abs_of_pos (by norm_num : (0:ℝ)<3)]
  exact add_le_add le_rfl (h.bound _)

theorem counter_move (h : Slope F.ν H) (hf : Regular B D M f ω) (u : ℝ) (x y : Point 2) :
    |counter F u ω x - counter F u ω y| ≤ H * D * dist x y := by
  have he := h.move (F.t+ω x) (F.t+ω y)
  rw [add_sub_add_left_eq_sub] at he
  rw [counter,counter,sub_sub_sub_cancel_left,sub_sub_sub_cancel_left,mul_assoc]
  exact he.trans (mul_le_mul_of_nonneg_left (hf.shift _ _) h.positive.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Profile.Transport.Ward
end
