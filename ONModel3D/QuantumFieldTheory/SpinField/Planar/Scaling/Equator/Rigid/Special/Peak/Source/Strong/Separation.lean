module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Strong.Annulus
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Cloud.Endpoint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Profile.Insertion.Pair.Region
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A screen whose physical outer radius is a fraction of the
separation acts directly on the two charged insertions. A larger
screen can enclose the support of their product. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong

open Filter MeasureTheory Real Set Critical NonGaussian
open Equator.Quiet.Profile.Insertion (Frame PositiveSource)
open Equator.Quiet.Profile
open QFTInfra.Foundation (Point)
open Stress.Fixed (Observable)
open Stress.Fixed.Gap.Report (unit unit_pos)
open StatisticalMechanics
open scoped Topology
open Equator.Quiet.Profile.Price (Paid)
open Cloud (leg)
open Equator.Quiet.Profile.Insertion (cut_zero)
open scoped Classical

variable {F : Frame} {A R b B C d : ℝ} {f : Point 2 → ℝ} {m n : ℕ} {z : Site}

theorem Placement.separate (a : Placement F 1 R b C m f)
    (hν : IsFreeBoundaryState betaChi F.ν) (hf : PositiveSource f B)
    (hd : 0 < d) (hu : 16*d ≤ 1) (ht : 2 ≤ exp F.t) (hr : 1 ≤ R)
    (hz : 8*R ≤ ‖F.position z‖) : F.Pairing f z d d (C/R^m) := by
  obtain ⟨k,n,hk,hn,h⟩ := a.placed
  have hh : (⌈8*d*exp F.t⌉₊:ℝ) ≤ exp F.t := by
    have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*d*exp F.t)
    linarith only [hi,ht,mul_le_mul_of_nonneg_right hu (exp_pos F.t).le]
  exact Frame.pairing_of_screen hν a.smooth hf.toCompactSource hf.nonneg h
    (Nat.cast_le.mp (by linarith only [hh,hk] : (⌈8*d*exp F.t⌉₊:ℝ) ≤ k))
    (by linarith only [hn,hh,ht,mul_le_mul_of_nonneg_right hz (exp_pos F.t).le,
      mul_le_mul_of_nonneg_right hr (exp_pos F.t).le])

theorem center_small (hu : 10^6*d ≤ 1) (hd : 0 < d) (ht : 10^6 ≤ exp F.t) :
    (⌈8*d*exp F.t⌉₊:ℝ) ≤ exp F.t/10^4 := by
  have hi := Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*d*exp F.t)
  linarith only [hi,ht,mul_le_mul_of_nonneg_right hu (exp_pos F.t).le]

theorem enclosed (hd : 0 < d) (hu : 10^6*d ≤ 1) (ht : 10^6 ≤ exp F.t)
    (hA : 1 ≤ A) (hn : A*exp F.t ≤ n) (hz : ‖F.position z‖+1 ≤ A) :
    box (8192*⌈8*d*exp F.t⌉₊) ∪ F.region z d ⊆ box n := by
  have hh := center_small hu hd ht
  refine Finset.union_subset (Critical.Cut.box_subset ?_) ?_
  · apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hh,hn,mul_le_mul_of_nonneg_right hA (exp_pos F.t).le,ht]
  intro y hy
  have hv := (F.moved_iff ..).mp hy
  rw [mem_box_norm]
  have he := norm_le_norm_sub_add (F.position y) (F.position z)
  rw [← dist_eq_norm,F.position_norm y] at he
  have hi := mul_le_mul_of_nonneg_right he (exp_pos F.t).le
  rw [div_mul_cancel₀ _ (exp_pos F.t).ne'] at hi
  linarith only [hi,hv,hn,hh,ht,mul_le_mul_of_nonneg_right hz (exp_pos F.t).le]

theorem apart (hd : 0 < d) (ht : 1 ≤ d*exp F.t) (hz : 10^7*d ≤ ‖F.position z‖) :
    Disjoint (F.region z d) (box (512*⌈8*d*exp F.t⌉₊)) := by
  refine Frame.outer_region ?_
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 8*d*exp F.t),
    mul_le_mul_of_nonneg_right hz (exp_pos F.t).le,ht]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Strong
end
