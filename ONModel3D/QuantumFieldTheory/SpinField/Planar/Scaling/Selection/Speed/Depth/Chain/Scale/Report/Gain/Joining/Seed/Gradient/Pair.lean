module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Trial.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Splice.Mean
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Splice.Mean
import Mathlib.Tactic.Ring

/-! Two independent finite words conditional on their common full exterior have the required local rows. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Seed

open Filter Finset MeasureTheory Reference Carrier
open Meet.Reading (positive project fiber Hilbert)
open Recovery.Letter (Word)
open Meet.Restart
open Reflect (windowField)
open Reflect.Trial (Admissible payment)
open Real (exp log)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {p : Letters A} {f : ∀ t, Word A t → ℝ} {i : Site}
    {L M m n R N r k C₀ L₀ : ℕ} {c d D K κ η : ℝ}

def shellWord (r : ℕ) (x : Word A R) : ↥(box R \ box r) → A := project sdiff_subset x

def resample (p : Letters A) (r : ℕ) (x z : Word A R) : ℝ :=
  if shellWord r z = shellWord r x then
    entries p (box R) x * inside p (box R) (box r) z else 0

theorem row (hp : ∀ V x, 0 < entries p V x) (r : ℕ) (x : Word A R) :
    ∑ z, resample p r x z = entries p (box R) x := by
  unfold resample shellWord
  rw [← sum_filter,← mul_sum,Carrier.inside_total hp,mul_one]

omit [Fintype A] [MeasurableSingletonClass A] in
theorem symmetric (p : Letters A) (r : ℕ) (x z : Word A R) :
    resample p r x z = resample p r z x := by
  unfold resample
  by_cases h : shellWord r z = shellWord r x
  · rw [ite_eq_left h,ite_eq_left h.symm,inside,inside]
    unfold shellWord at h
    rw [h]
    ring
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

omit [MeasurableSingletonClass A] in
theorem weighted (p : Letters A) (r : ℕ) (x : Word A R) (F : Word A R → ℝ) :
    ∑ z, resample p r x z * F z = entries p (box R) x *
      border p (box R) (box r) F (shellWord r x) := by
  rw [border,mul_sum,sum_filter]
  refine sum_congr rfl fun z _ => ?_
  change resample p r x z * F z = if shellWord r z = shellWord r x then _ else _
  by_cases h : shellWord r z = shellWord r x <;> simp [resample,h,mul_assoc]

variable [Nonempty A]

theorem admissible (hp : ∀ V x, 0 < entries p V x) (hh : Homogeneous p)
    (hr : n+m ≤ R) (r : ℕ) :
    Admissible (R := R) p m r n 1 (resample p r) := by
  constructor
  · intro x z
    unfold resample
    split
    · exact mul_nonneg (hp _ _).le (div_pos (hp _ _) (hp _ _)).le
    exact le_rfl
  · intro x z he
    have h : shellWord r z = shellWord r x := by
      by_contra hn
      exact he (ite_eq_right hn)
    exact Reflect.Trial.outer_letters h.symm
  · intro z
    rw [one_mul,← row hp r z]
    exact le_of_eq (sum_congr rfl fun x _ => symmetric _ _ x z)
  · intro i hi y
    have hsub : StatisticalMechanics.move i (box m) ⊆ box R :=
      fun _ hx => Critical.Cut.box_subset hr (translated_box_mem hi hx)
    simp_rw [row hp,one_mul]
    exact le_of_eq (Reflect.slice_mass hh hsub y)

end Seed

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
