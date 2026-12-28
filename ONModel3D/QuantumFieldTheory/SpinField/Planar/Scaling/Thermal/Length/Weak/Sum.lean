module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Prefix

/-! Rejoin all continuations after deleting a vertex weight
on the inside of a cut. Sites in the test sum need not belong to
the stopping region. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory NonGaussian NonGaussian.Bridge Arrival
open scoped ENNReal

variable {I E α : Type} [Fintype I] [Fintype E] [DecidableEq I] (g : Graph I E)
    {q : I → ℝ} {a b : I} {A B : I → Prop} {c K : ℝ}

theorem terminal_visit (hq : 0 ≤ q) (a : I) (hb : A b) :
    visit g q a b A = ENNReal.ofReal (response g q a b) := by
  rw [← ordinary_total g hq]
  refine tsum_congr fun w => ?_
  by_cases h : ordinary g q a b w = 0
  · rw [h,mul_zero]
  have he : b ∈ w := by
    cases w with
    | nil => exact (h rfl).elim
    | cons i w =>
      have he := (ordinary_ends g q h).2
      rw [finish_last] at he
      exact (Option.some.inj he) ▸ finish_mem i w
  rw [mark,ite_eq_left (show ∃ i ∈ w, A i from ⟨b,he,hb⟩),one_mul]

theorem visit_sum (hq : 0 ≤ q) (hQ : q ≤ 1) (ha : ¬ A a) (hs : ∀ i, B i → A i)
    (ht : ∀ i, ¬ A i → q i = 1) (hc : 0 ≤ c) (hK : 0 ≤ K) (S : Finset α) (F : α → I)
    (he : ∀ j r, Entered g 1 A j r →
      c * (visit g r j b B).toReal ≤ K * ∑ i ∈ S, response g (q * r) j (F i)) :
    c * (visit g 1 a b B).toReal ≤ K * ∑ i ∈ S, response g q a (F i) := by
  let R (i : α) (j : I) (r : I → ℝ) := ENNReal.ofReal (response g r j (F i))
  let H (j : I) (r : I → ℝ) := ∑ i ∈ S, R i j r
  have hm (i : α) (j : I) : Measurable (R i j) :=
    (continuous_response g j (F i)).measurable.ennreal_ofReal
  have hh (j : I) : Measurable (H j) := Finset.measurable_sum _ fun i _ => hm i j
  have hsum (j : I) (r : I → ℝ) : 0 ≤ ∑ i ∈ S, response g r j (F i) :=
    Finset.sum_nonneg fun _ _ => response_nonneg _ _ _ _
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (hsum a q))).mp
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (visit_finite g zero_le_one),
    ENNReal.ofReal_mul hK, ENNReal.ofReal_sum_of_nonneg (fun i _ => response_nonneg g q a (F i))]
  refine le_trans ?_ (mul_le_mul_right
    (Finset.sum_le_sum fun i (_ : i ∈ S) => visit_le g (a := a) (b := F i) (B := A) hq) _)
  simp_rw [visit_self g hq]
  rw [← enter_sum g S hm, ← enter_mul g _ hh]
  refine visit_delete g hq hQ ha hs ht (fun j => (hh j).const_mul _) fun j r hr => ?_
  have h := ENNReal.ofReal_le_ofReal (he j r hr)
  rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal (visit_finite g hr.nonnegative),
    ENNReal.ofReal_mul hK,
    ENNReal.ofReal_sum_of_nonneg (fun i _ => response_nonneg g (q*r) j (F i))] at h
  exact h

theorem first_sum (hq : 0 ≤ q) (hQ : q ≤ 1) (ha : ¬ A a) (hb : A b)
    (ht : ∀ i, ¬ A i → q i = 1) (hc : 0 ≤ c) (hK : 0 ≤ K) (S : Finset α) (F : α → I)
    (he : ∀ j r, Entered g 1 A j r →
      c * response g r j b ≤ K * ∑ i ∈ S, response g (q * r) j (F i)) :
    c * response g 1 a b ≤ K * ∑ i ∈ S, response g q a (F i) := by
  have h := visit_sum g hq hQ ha (fun _ h => h) ht hc hK S F (b := b) (B := A)
  rw [terminal_visit g zero_le_one a hb, ENNReal.toReal_ofReal (response_nonneg _ _ _ _)] at h
  refine h fun j r hr => ?_
  rw [terminal_visit g hr.nonnegative j hb, ENNReal.toReal_ofReal (response_nonneg _ _ _ _)]
  exact he j r hr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
