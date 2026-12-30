module

public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The alternating coefficient of a family of observations on
subsets of a finite partition. Adding an atom corresponds to taking
a first difference, and summing the coefficients inverts the transform. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation

open Finset

variable {ι : Type*} [DecidableEq ι] {S U W : Finset ι} {i j k l : ι}
    {f g : Finset ι → ℝ}

def sum (f : Finset ι → ℝ) (S : Finset ι) : ℝ := ∑ T ∈ S.powerset, f T

def alternating (f : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ T ∈ S.powerset, (-1:ℝ)^(S.card-T.card) * f T

omit [DecidableEq ι] in
theorem alternating_congr (h : ∀ T ⊆ S, f T = g T) : alternating f S = alternating g S :=
  Finset.sum_congr rfl fun T hT => by rw [h T (mem_powerset.mp hT)]

theorem alternating_insert (f : Finset ι → ℝ) (hi : i ∉ S) :
    alternating f (insert i S) = alternating (fun U => f (insert i U) - f U) S := by
  rw [alternating,alternating,sum_powerset_insert hi,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT => ?_
  have h := mem_powerset.mp hT
  have hl := card_le_card h
  rw [card_insert_of_notMem hi,card_insert_of_notMem (notMem_mono h hi),
    show S.card+1-T.card = S.card-T.card+1 by omega,
    show S.card+1-(T.card+1) = S.card-T.card by omega,pow_succ]
  ring

theorem inversion (f : Finset ι → ℝ) (S : Finset ι) :
    sum (alternating f) S = f S := by
  induction S using Finset.induction_on generalizing f with
  | empty => simp [sum,alternating]
  | @insert i S hi ih =>
    rw [sum,sum_powerset_insert hi,show ∑ T ∈ S.powerset, alternating f T = f S from ih f]
    have he : (∑ T ∈ S.powerset, alternating f (insert i T)) =
        sum (alternating (fun T => f (insert i T) - f T)) S :=
      Finset.sum_congr rfl fun T hT => alternating_insert f (notMem_mono (mem_powerset.mp hT) hi)
    rw [he,ih]
    ring

def difference (f : Finset ι → ℝ) (i j : ι) (S : Finset ι) : ℝ :=
  f (insert i S) + f (insert j S) - f S - f (insert i (insert j S))

theorem difference_sum (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S) (f : Finset ι → ℝ) :
    difference (sum f) i j S = -∑ T ∈ S.powerset, f (insert i (insert j T)) := by
  rw [difference,sum,sum,sum,sum,sum_powerset_insert hi,
    sum_powerset_insert (show i ∉ insert j S by simp [hij,hi]),
    sum_powerset_insert hj,sum_powerset_insert hj]
  ring

theorem difference_eq (hij : i ≠ j) (hi : i ∉ S) (hj : j ∉ S)
    (h : ∀ T ⊆ S, f (insert i (insert j T)) = -alternating g T) :
    difference (sum f) i j S = g S := by
  rw [difference_sum hij hi hj,
    Finset.sum_congr rfl (fun T hT => h T (mem_powerset.mp hT)),Finset.sum_neg_distrib,neg_neg]
  exact inversion g S

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Valuation
