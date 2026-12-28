module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Tail.Label
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Moment of the sum over assigned signs

The two averages appearing in the matching recursion are the mean
singleton weight and the mean ordered pair weight. Repeated windows
are retained in the second average. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Window.Ramp.Dual
open scoped ENNReal

namespace Signs.Tail

open FixedCenter.Large.Wick (matching matching_empty matching_eq)

variable {ι X : Type} [DecidableEq ι] [Fintype ι] [Fintype X]

def first (m : X → ℝ) : ℝ := (∑ x, m x) / Fintype.card X

def second (B : X → X → ℝ) : ℝ :=
  (∑ x, ∑ y, B x y) / (Fintype.card X : ℝ) ^ 2

def total (m : X → ℝ) (B : X → X → ℝ) (S : Finset ι) : ℝ :=
  ∑ u, assignment m B S u

variable [Nonempty X] {m : X → ℝ} {B : X → X → ℝ}

theorem total_step (m : X → ℝ) (hB : ∀ x y, B x y = B y x) {i : ι} {S : Finset ι}
    (hi : i ∈ S) :
    total m B S = first m * total m B (S.erase i) +
      ∑ j ∈ S.erase i, second B * total m B ((S.erase i).erase j) := by
  have h (u : ι → X) :
      assignment m B S u = m (u i) * assignment m B (S.erase i) u +
        ∑ j ∈ S.erase i, B (u i) (u j) * assignment m B ((S.erase i).erase j) u :=
    matching_eq (fun i j => hB (u i) (u j)) hi
  simp only [total,h,sum_add_distrib]
  refine congrArg₂ (· + ·) (sum_one i m (assignment_update m B (notMem_erase i S))) ?_
  rw [sum_comm]
  exact sum_congr rfl fun j hj =>
    sum_two (ne_of_mem_erase hj).symm B
      (assignment_update m B (fun h => notMem_erase i S (mem_of_mem_erase h)))
      (assignment_update m B (notMem_erase j _))

theorem total_le (hB : ∀ x y, B x y = B y x) (hm : 0 ≤ first m) (hb : 0 ≤ second B)
    {d : ℝ} (hd : 0 < d) (ht : d * first m + Fintype.card ι * second B ≤ d ^ 2)
    (S : Finset ι) :
    total m B S ≤ (Fintype.card X : ℝ) ^ Fintype.card ι * d ^ S.card := by
  let K := (Fintype.card X : ℝ) ^ Fintype.card ι
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|⟨i,hi⟩
    · simp [total,assignment,matching_empty]
    let T := S.erase i
    have hs : T ⊂ S := erase_ssubset hi
    have hp : 0 ≤ K * d ^ T.card := by unfold K; positivity
    have hu (j) (hj : j ∈ T) :
        d * (second B * total m B (T.erase j)) ≤ second B * (K * d ^ T.card) := by
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ hb
      apply (mul_le_mul_of_nonneg_left
        (ih _ (Finset.ssubset_of_subset_of_ssubset (erase_subset j T) hs)) hd.le).trans
      rw [← card_erase_add_one hj,pow_succ']
      exact le_of_eq (mul_left_comm _ _ _)
    have hv : d * first m + T.card * second B ≤ d ^ 2 :=
      le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (card_le_univ T)) hb)) ht
    apply le_of_mul_le_mul_left _ hd
    rw [total_step m hB hi,mul_add,mul_sum,← mul_assoc]
    apply (add_le_add (mul_le_mul_of_nonneg_left (ih T hs) (mul_nonneg hd.le hm))
      (sum_le_sum hu)).trans
    rw [sum_const,nsmul_eq_mul,← mul_assoc (T.card : ℝ),← add_mul]
    apply (mul_le_mul_of_nonneg_right hv hp).trans
    rw [← card_erase_add_one hi,pow_succ' d (S.erase i).card]
    change d ^ 2 * (K * d ^ T.card) ≤ d * (K * (d * d ^ T.card))
    exact le_of_eq (by ring)

end Signs.Tail

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic
end
