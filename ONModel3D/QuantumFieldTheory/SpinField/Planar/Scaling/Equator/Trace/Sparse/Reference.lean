module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Combination
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse.Match
import Mathlib.Tactic.Linarith

/-! # Comparison with a single tensor column on each finite block -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed (Observable IsBoundedObservable)
open Stress.Fixed.Shell.Slide (Local upper)
open QFTInfra.LatticeMaximalCorrelation (Normal shift incr shift_shift shift_sub shift_incr)
open scoped Topology

variable {ν : Collision.State} {X Y : Observable} {k l d : ℕ}
open Difference (step)

variable {U V : Column}

theorem Ready.add (hu : Ready U) (hv : Ready V) : Ready (U+V) :=
  fun i => (hu i).add (hv i)

theorem divergence_add (U V : Column) :
    divergence (U+V) = divergence U + divergence V := by
  have h := divergence_sub (U+V) V
  rw [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

variable (hν : IsFreeBoundaryState betaChi ν)
include hν

theorem energy_anti (hu : Ready U) (hk : k ≤ l) : energy ν l U ≤ energy ν k U :=
  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (size_nonneg ..)
    (size_anti hν (hu i) (Nat.mul_le_mul_left _ hk)) 2

theorem energy_add (hu : Ready U) (hv : Ready V) (d : ℕ) :
    energy ν d (U+V) ≤ 2 * energy ν d U + 2 * energy ν d V := by
  simp only [energy,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  refine (pow_le_pow_left₀ (size_nonneg ..) (size_add hν (hu i) (hv i) (gap d)) 2).trans ?_
  nlinarith only [sq_nonneg (size ν (gap d) (U i) - size ν (gap d) (V i))]

theorem expense_add (hu : Ready U) (hv : Ready V) (hd : 0 < d) :
    expense ν d (U+V) ≤ 2 * expense ν d U + 2 * energy ν d V := by
  simp only [expense,energy,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h := slope_sub hν ((hu i).add (hv i)) (hu i) i hd
  rw [add_sub_cancel_left] at h
  refine (pow_le_pow_left₀ (slope_nonneg ..) h 2).trans ?_
  nlinarith only [sq_nonneg (size ν (gap d) (V i) - slope ν d i (U i))]

theorem fixed_sum (hu : Ready U) (L n : ℕ) :
    (∑ i ∈ Finset.range L, expense ν (2^i*(n+1)) U) ≤ 4 * energy ν (n+1) U := by
  simpa only [bill,rate,defect,fee,size_sq hν (hu _),sub_self,Finset.sum_const_zero,mul_zero,
    add_zero] using expense_sum hν (W := fun _ => U) (fun _ _ => hu) L n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Sparse
end
