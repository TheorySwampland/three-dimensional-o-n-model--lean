module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit.Basic
import Mathlib.Algebra.QuadraticDiscriminant

/-! Cauchy on the two labelled choices for a specified terminal
bridge, followed by removal of the other response. The clock is
integrated on the original graph, before any depletion. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit

open NonGaussian.Bridge Current.Twist.Row.Label

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : Graph I E) {q : I → ℝ} (x x' u v : I) {F H : (I → ℝ) → ℝ}

theorem see_mono (hq : 0 ≤ q) (hF : Continuous F) (hH : Continuous H)
    (h : ∀ r, 0 ≤ r → r ≤ q → F r ≤ H r) :
    see G q x x' u v F ≤ see G q x x' u v H :=
  add_le_add (Moment.attach_mono G _ _ _ _ hq hF hH h)
    (Moment.attach_mono G _ _ _ _ hq hF hH h)

theorem cauchy (hq : 0 ≤ q) (hu : q ≤ 1) (hF : Continuous F) :
    see G q x x' u v F ^ 2 ≤
      Arrival.four G x x' u v q * see G q x x' u v (fun r => F r ^ 2) := by
  have h (b : ℝ) : 0 ≤ Arrival.four G x x' u v q * (b * b) +
      (2 * see G q x x' u v F) * b + see G q x x' u v (fun r => F r ^ 2) := by
    let A : (I → ℝ) → ℝ := fun _ => 1
    let B := fun r => (b * b) * A r
    let D := fun r => (2 * b) * F r
    have hb : Continuous B := continuous_const.mul continuous_const
    have hd : Continuous D := continuous_const.mul hF
    have hn : 0 ≤ see G q x x' u v (fun r => B r + D r + F r ^ 2) := by
      apply see_nonneg G x x' u v hq
      intro r _ _
      exact (sq_nonneg (b + F r)).trans_eq (by unfold B D A; ring)
    rw [see_add (F := fun r => B r + D r) (H := fun r => F r ^ 2) G x x' u v hq
      (hb.add hd) (hF.pow 2), see_add G x x' u v hq hb hd] at hn
    unfold B D A at hn
    rw [see_mul G x x' u v q (b * b) (fun _ => 1), see_mul G x x' u v q (2 * b) F,
      see_one G q x x' u v hq hu] at hn
    exact hn.trans_eq (by ring)
  have hd := discrim_le_zero h
  unfold discrim at hd
  linarith only [hd]

theorem attach_le (hq : 0 ≤ q) (hF : Continuous F) (hn : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    Moment.attach G q x x' v u F ≤ response G q x' u * Chain.see G q x v F := by
  rw [Moment.attach, ← Chain.see_mul]
  apply Chain.see_mono G hq x v (hF.mul (continuous_response ..)) (continuous_const.mul hF)
  intro r hr h
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (response_mono G h x' u) (hn r hr h)

theorem extract (hq : 0 ≤ q) (hF : Continuous F) (hn : ∀ r, 0 ≤ r → r ≤ q → 0 ≤ F r) :
    see G q x x' u v F ≤ response G q x' u * Chain.see G q x v F +
      response G q x u * Chain.see G q x' v F :=
  add_le_add (attach_le G x x' u v hq hF hn) (attach_le G x' x u v hq hF hn)

theorem second_le (hq : 0 ≤ q) (D : Finset α) (P : α → I) :
    see G q x x' u v (fun r => clock q D P r ^ 2) ≤
      response G q x' u * second G q D P x v + response G q x u * second G q D P x' v :=
  extract G x x' u v hq ((continuous_clock q D P).pow 2) (fun _ _ _ => sq_nonneg _)

theorem clock_subset (hq : 0 ≤ q) {T D : Finset α} (h : T ⊆ D) (P : α → I) :
    see G q x x' u v (clock q T P) ≤ see G q x x' u v (clock q D P) :=
  see_mono G x x' u v hq (continuous_clock q T P) (continuous_clock q D P)
    (fun _ _ hr => Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sub_nonneg.mpr (hr _)))

theorem marked_square (hq : 0 ≤ q) (hu : q ≤ 1) {T D : Finset α} (h : T ⊆ D) (P : α → I) :
    (∑ i ∈ T, see G q x x' u v (fun r => q (P i) - r (P i))) ^ 2 ≤
      Arrival.four G x x' u v q *
        (response G q x' u * second G q D P x v + response G q x u * second G q D P x' v) := by
  rw [← see_clock G x x' u v hq T P]
  have hn : 0 ≤ see G q x x' u v (clock q T P) :=
    see_nonneg G x x' u v hq (fun _ _ hr => Finset.sum_nonneg fun _ _ => sub_nonneg.mpr (hr _))
  exact (pow_le_pow_left₀ hn (clock_subset G x x' u v hq h P) 2).trans
    ((cauchy G x x' u v hq hu (continuous_clock q D P)).trans
      (mul_le_mul_of_nonneg_left (second_le G x x' u v hq D P) (Arrival.four_nonneg ..)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Marked.Visit
