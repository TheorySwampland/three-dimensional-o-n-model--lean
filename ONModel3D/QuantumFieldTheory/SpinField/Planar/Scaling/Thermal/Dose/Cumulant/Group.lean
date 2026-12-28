module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Vacuum

/-! Splitting a compensated word by an arbitrary grouping of its labels.
Only the cumulant blocks meeting two or more groups remain in the outer
sum. The remaining slots of each group are corrected together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Partition
open Finset

variable {I L : Type} [DecidableEq I] [DecidableEq L] [Fintype L]

/-- Inverse of the identity for a product of corrected words. -/
theorem wick_split (k : Series I ℝ) (t : I → ℝ) (g : I → L) :
    wick k t = expo (-cross g k) * groups g (wick k t) := by
  have he : groups g (wick k t) = wick k t * expo (cross g k) := funext (prod_wick g k t)
  rw [he, mul_left_comm, expo_neg_mul, mul_one]

/-- A partition of the subset of labels consumed by crossing blocks. -/
abbrev Choice (I : Type) [DecidableEq I] := Σ s : Finset I, Finpartition s

def Valid (g : I → L) (Q : I → Prop) (K : ℕ) (q : Choice I) : Prop :=
  ∀ A ∈ q.2.parts, (∀ i ∈ A, Q i) ∧ A.card ≤ K ∧ ¬ Within g A

variable [Fintype I]

open scoped Classical in
def choices (g : I → L) (Q : I → Prop) (K : ℕ) : Finset (Choice I) :=
  univ.filter (Valid g Q K)

omit [DecidableEq L] [Fintype L] in
theorem mem_choices {g : I → L} {Q : I → Prop} {K : ℕ} {q : Choice I} :
    q ∈ choices g Q K ↔ Valid g Q K q := by simp [choices]

/-- Allow cumulant blocks only on the thermal labels. -/
def restrict (Q : I → Prop) [DecidablePred Q] (k : Series I ℝ) : Series I ℝ :=
  Series.cut (fun A : Finset I => ∀ i ∈ A, Q i) k

omit [Fintype L] in
private theorem cross_apply (k : Series I ℝ) (g : I → L) (Q : I → Prop) [DecidablePred Q]
    (K : ℕ) (A : Finset I) :
    (-cross g (restrict Q (truncate K k))) A =
      if (∀ i ∈ A, Q i) ∧ A.card ≤ K ∧ ¬ Within g A then -k A else 0 := by
  simp only [Series.neg_apply, cross, restrict, truncate, Series.cut]
  split_ifs <;> first | rfl | tauto | exact neg_zero

theorem expand (k : Series I ℝ) (t : I → ℝ) (g : I → L) (Q : I → Prop)
    [DecidablePred Q] (K : ℕ) :
    wick (restrict Q (truncate K k)) t univ =
      ∑ q ∈ choices g Q K, (∏ A ∈ q.2.parts, -k A) *
        ∏ l, wick (restrict Q (truncate K k)) t (q.1ᶜ.filter fun i => g i = l) := by
  classical
  let κ := restrict Q (truncate K k)
  let F := fun s : Finset I => groups g (wick κ t) sᶜ
  have he : wick κ t univ =
      ∑ q : Choice I, (∏ A ∈ q.2.parts, (-cross g κ) A) * F q.1 := by
    rw [wick_split κ t g, Series.mul_apply, powerset_univ, Fintype.sum_sigma]
    refine sum_congr rfl fun S _ => ?_
    rw [expo, sum_mul, ← compl_eq_univ_sdiff]
  refine he.trans ?_
  rw [choices, sum_filter]
  refine sum_congr rfl fun q _ => ?_
  split_ifs with h
  · refine congrArg (· * F q.1) (prod_congr rfl fun A hA => ?_)
    rw [show κ = restrict Q (truncate K k) from rfl, cross_apply, ite_eq_left (h A hA)]
  · unfold Valid at h
    push Not at h
    obtain ⟨A,hA,hA'⟩ := h
    have h0 : (-cross g κ) A = 0 := by
      rw [show κ = restrict Q (truncate K k) from rfl, cross_apply]
      split_ifs with ha
      · exact (ha.2.2 (hA' ha.1 ha.2.1)).elim
      · rfl
    rw [prod_eq_zero hA h0, zero_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
