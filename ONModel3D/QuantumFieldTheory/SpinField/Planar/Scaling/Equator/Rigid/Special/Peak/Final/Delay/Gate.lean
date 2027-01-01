module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Delay.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cap.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Tube
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Locate the two logarithmic cutoffs in the physical quadratic coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay

open Critical NonGaussian Filter Real Set MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame)
open QFTInfra.Foundation (Point radius)
open Source.Lattice (Window)
open Source.Motion (D)
open scoped Topology

variable {ν : Construction.Mesh.Grid.Law} {S : LatticeFamily} {p : RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}

open Source (quadratic quadratic_nonneg)
open Source.Motion (Q Q_nonneg D_pos quadratic_atPoint quadratic_norm shiftTime atPoint)
open Source.Cap (gate gate_zero window window_range opposite_origin)
open Source.Lattice (quadratic_lower)
open Equator.Quiet.Sphere (chord)
variable {x y : Point 2} {n m j a b σ t v R B C H K s : ℝ}

def mask (n σ : ℝ) (x : Point 2) := window n (atPoint σ x)

theorem mask_mem (n σ : ℝ) (x : Point 2) : mask n σ x ∈ Icc (0:ℝ) 1 := window_range ..

theorem mask_eq (hσ : 0 ≤ σ) (n : ℝ) (x : Point 2) :
    mask n σ x = gate n (Q σ x/D σ x)*gate n (D σ x)⁻¹ := by
  have hh : 1 - chord 0 (atPoint σ x)/4 = (D σ x)⁻¹ := by
    rw [opposite_origin,quadratic_atPoint hσ,D]
  have ht : chord 0 (atPoint σ x)/4 = Q σ x/D σ x := by
    rw [← sub_sub_cancel 1 (chord 0 (atPoint σ x)/4),hh,eq_div_iff (D_pos hσ x).ne']
    rw [sub_mul,inv_mul_cancel₀ (D_pos hσ x).ne',one_mul,D,add_sub_cancel_left]
  rw [mask,window,hh,ht]

theorem active (hσ : 0 ≤ σ) (hx : mask n σ x ≠ 0) :
    exp (-n) ≤ Q σ x ∧ D σ x ≤ exp n := by
  rw [mask_eq hσ] at hx
  have hl := (lt_of_not_ge fun h => left_ne_zero_of_mul hx (gate_zero h)).le
  have hr := (lt_of_not_ge fun h => right_ne_zero_of_mul hx (gate_zero h)).le
  rw [exp_neg] at hr
  exact ⟨hl.trans (div_le_self (Q_nonneg hσ _) (le_add_of_nonneg_right (Q_nonneg hσ _))),
    (inv_le_inv₀ (exp_pos _) (D_pos hσ _)).mp hr⟩

theorem gate_one (h : exp (1-n) ≤ a) : gate n a = 1 := by
  have ha := (exp_pos _).trans_le h
  have ht := (le_log_iff_exp_le ha).mpr h
  rw [gate,ite_eq_left ha,smoothTransition.one_of_one_le (by linarith only [ht])]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Delay
end
