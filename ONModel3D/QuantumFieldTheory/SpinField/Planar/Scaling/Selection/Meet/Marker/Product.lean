module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Products

/-! Changing one slot at a time in a terminal subword. Other slots may
have already been replaced by their sphere readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker

open Filter Finset

open MeasureTheory

variable {Ω : Type*} {I : Type} [DecidableEq I] {S A : Finset I} {i : I}

/-- Factors already changed are read from f, the others from g. -/
def mix (A : Finset I) (f g : I → Ω → ℝ) (i : I) : Ω → ℝ :=
  if i ∈ A then f i else g i

/-- Joint reading of the indicated subword. -/
def word (S : Finset I) (f : I → Ω → ℝ) (x : Ω) : ℝ :=
  ∏ i ∈ S, f i x

/-- Exterior product when one leg is changed. -/
def rest (S A : Finset I) (i : I) (f g : I → Ω → ℝ) (x : Ω) : ℝ :=
  word (S.erase i) (mix A f g) x

theorem mixed_full (f g : I → Ω → ℝ) (S : Finset I) (x : Ω) :
    word S (mix S f g) x = word S f x :=
  prod_congr rfl fun i hi => by rw [mix, ite_eq_left hi]

theorem mixed_empty (f g : I → Ω → ℝ) (S : Finset I) (x : Ω) :
    word S (mix ∅ f g) x = word S g x :=
  prod_congr rfl fun i _ => by rw [mix, ite_eq_right (notMem_empty i)]

theorem mixed_insert (f g : I → Ω → ℝ) (hi : i ∈ S) (A : Finset I) (x : Ω) :
    word S (mix (insert i A) f g) x = f i x * rest S A i f g x := by
  rw [word, ← mul_prod_erase _ _ hi]
  congr 1
  · rw [mix, ite_eq_left (mem_insert_self _ _)]
  · apply prod_congr rfl
    intro j hj
    simp only [mix, mem_insert, (mem_erase.mp hj).1, false_or]

theorem mixed_before (f g : I → Ω → ℝ) (hi : i ∈ S) (ha : i ∉ A) (x : Ω) :
    word S (mix A f g) x = g i x * rest S A i f g x := by
  rw [word, ← mul_prod_erase _ _ hi]
  simp only [mix, ite_eq_right ha, rest, word]

variable [MeasurableSpace Ω] {μ : Measure Ω} {f g : I → Ω → ℝ} {ε : ℝ}

theorem compare_word (h : ∀ A ⊆ S, ∀ i ∈ S, i ∉ A →
    |(∫ x, f i x * rest S A i f g x ∂μ) -
      ∫ x, g i x * rest S A i f g x ∂μ| ≤ ε) :
    |(∫ x, word S f x ∂μ) - ∫ x, word S g x ∂μ| ≤ S.card * ε := by
  have hs : |(∫ x, word S (mix S f g) x ∂μ) - ∫ x, word S (mix ∅ f g) x ∂μ| ≤
      ∑ _i ∈ S, ε := by
    refine Critical.Activation.telescope S
      (fun A => ∫ x, word S (mix A f g) x ∂μ) (fun _ => ε) ?_
    intro A ha i hi hi'
    simp only [mixed_insert f g hi, mixed_before f g hi hi']
    exact h A ha i hi hi'
  simpa only [mixed_full, mixed_empty, sum_const, nsmul_eq_mul] using hs

/-- The second moment only needs a one-sided comparison, because Jensen
is used before switching the conditional second moment. -/
theorem compare_square (h : ∀ A ⊆ S, ∀ i ∈ S, i ∉ A →
    (∫ x, f i x ^ 2 * rest S A i f g x ^ 2 ∂μ) ≤
      (∫ x, g i x ^ 2 * rest S A i f g x ^ 2 ∂μ) + ε) :
    (∫ x, word S f x ^ 2 ∂μ) ≤ (∫ x, word S g x ^ 2 ∂μ) + S.card * ε := by
  have hs (A : Finset I) (ha : A ⊆ S) :
      (∫ x, word S (mix A f g) x ^ 2 ∂μ) ≤ (∫ x, word S g x ^ 2 ∂μ) + A.card * ε := by
    induction A using Finset.induction_on with
    | empty => simp only [mixed_empty, card_empty, Nat.cast_zero, zero_mul, add_zero, le_refl]
    | @insert i A hi ih =>
      have hA := (insert_subset_iff.mp ha).2
      have hi' := (insert_subset_iff.mp ha).1
      have hp := ih hA
      simp only [mixed_before f g hi' hi, mul_pow] at hp
      simp only [mixed_insert f g hi', mul_pow, card_insert_of_notMem hi,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul, ← add_assoc]
      exact (h A hA i hi' hi).trans (add_le_add_left hp _)
  simpa only [mixed_full] using hs S Subset.rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Marker
