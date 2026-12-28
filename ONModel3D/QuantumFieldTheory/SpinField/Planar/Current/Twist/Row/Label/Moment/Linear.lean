module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment.Pair
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Additive readings of the ordinary bridge and the two choices of
which weak chain carries the clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment

open MeasureTheory NonGaussian.Bridge Chain
open Finset

variable {I E α β : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (D : Finset α) (P : α → I) (y v a b : I)
    {F H : (I → ℝ) → ℝ}

theorem see_add (hq : 0 ≤ q) (hf : Continuous F) (hh : Continuous H) :
    see G q y v (fun r => F r + H r) = see G q y v F + see G q y v H :=
  integral_add (integrable_end G hq _ _ hf) (integrable_end G hq _ _ hh)

theorem attach_add (hq : 0 ≤ q) (hf : Continuous F) (hh : Continuous H) :
    attach G q y v a b (fun r => F r + H r) =
      attach G q y v a b F + attach G q y v a b H := by
  simp only [attach, add_mul]
  exact see_add G _ _ hq (hf.mul (continuous_response ..)) (hh.mul (continuous_response ..))

theorem attach_scale (q : I → ℝ) (c : ℝ) (F : (I → ℝ) → ℝ) :
    attach G q y v a b (fun r => c * F r) = c * attach G q y v a b F := by
  simp only [attach, mul_assoc]
  exact see_mul ..

theorem coupled_add (hq : 0 ≤ q) (hf : Continuous F) (hh : Continuous H) :
    coupled G q D P y v (fun r => F r + H r) =
      coupled G q D P y v F + coupled G q D P y v H := by
  simp only [coupled, attach_add _ _ _ _ _ hq hf hh, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => add_add_add_comm ..

theorem coupled_scale (q : I → ℝ) (c : ℝ) (F : (I → ℝ) → ℝ) :
    coupled G q D P y v (fun r => c * F r) = c * coupled G q D P y v F := by
  simp only [coupled, attach_scale, mul_sum, mul_add]

theorem attach_sum (hq : 0 ≤ q) (T : Finset β) {f : β → (I → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    attach G q y v a b (fun r => ∑ i ∈ T, f i r) =
      ∑ i ∈ T, attach G q y v a b (f i) := by
  simp only [attach, sum_mul]
  exact see_sum G hq y a T (f := fun i r => f i r * response G r v b)
    fun i => (hf i).mul (continuous_response ..)

theorem coupled_sum (hq : 0 ≤ q) (T : Finset β) {f : β → (I → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    coupled G q D P y v (fun r => ∑ i ∈ T, f i r) =
      ∑ i ∈ T, coupled G q D P y v (f i) := by
  simp only [coupled, attach_sum _ _ _ _ _ hq T hf, ← sum_add_distrib]
  rw [sum_comm (s := T)]
  exact sum_congr rfl fun _ _ => sum_comm

variable (w : ℝ)

/-- w is the inverse of the volume squared times the ordinary unit. -/
def expense (G : Graph I E) (q : I → ℝ) (D : Finset α) (P : α → I)
    (y v : I) (w : ℝ) (F : (I → ℝ) → ℝ) :=
  see G q y v F + w * coupled G q D P y v F

theorem expense_nonneg (hq : 0 ≤ q) (hw : 0 ≤ w)
    (hf : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) : 0 ≤ expense G q D P y v w F :=
  add_nonneg (integral_nonneg_of_ae ((Marked.law_bound G y v hq).mono fun _ h =>
    hf _ h.1 h.2)) (mul_nonneg hw (coupled_nonneg G D P y v hq hf))

theorem expense_mono (hq : 0 ≤ q) (hw : 0 ≤ w) (hf : Continuous F) (hh : Continuous H)
    (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ H r) :
    expense G q D P y v w F ≤ expense G q D P y v w H :=
  add_le_add (see_mono G hq y v hf hh h)
    (mul_le_mul_of_nonneg_left (coupled_mono G D P y v hq hf hh h) hw)

theorem expense_sum (hq : 0 ≤ q) (T : Finset β) {f : β → (I → ℝ) → ℝ}
    (hf : ∀ i, Continuous (f i)) :
    expense G q D P y v w (fun r => ∑ i ∈ T, f i r) =
      ∑ i ∈ T, expense G q D P y v w (f i) := by
  simp only [expense, see_sum G hq _ _ T hf, coupled_sum G _ _ _ _ hq T hf,
    sum_add_distrib, mul_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Moment
