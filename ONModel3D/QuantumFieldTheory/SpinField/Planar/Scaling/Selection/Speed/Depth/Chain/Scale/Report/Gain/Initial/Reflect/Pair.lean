module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Thin.Tail
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Two samples share a report. A comparison may fail on a small
mass of pairs, even if neither marginal marks those pairs as bad. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset Real
open scoped Classical

variable {X Y : Type*} [Fintype X]

/-- The two marginals have a common upper factor. -/
structure Joined (p q : X → ℝ) (r : X → Y) (D : ℝ) (ξ : X → X → ℝ) : Prop where
  nonneg : ∀ x z, 0 ≤ ξ x z
  common : ∀ x z, ξ x z ≠ 0 → r x = r z
  left : ∀ x, ∑ z, ξ x z ≤ D * p x
  right : ∀ z, ∑ x, ξ x z ≤ D * q z

def pairCost (ξ : X → X → ℝ) (U : X → X → Prop) :=
  ∑ x, ∑ z, if U x z then ξ x z else 0

/-- The mass violating a one-sided bound on a difference of readings. -/
def Crosses (p q : X → ℝ) (r : X → Y) (D : ℝ) (F : X → ℝ) (η E : ℝ) : Prop :=
  ∀ ξ, Joined p q r D ξ → pairCost ξ (fun x z => η < F x - F z) ≤ E

variable {p q : X → ℝ} {r : X → Y} {D η E : ℝ} {F : X → ℝ} {ξ : X → X → ℝ}

theorem Joined.swap (h : Joined p q r D ξ) : Joined q p r D (fun x z => ξ z x) :=
  ⟨fun x z => h.nonneg z x, fun x z hx => (h.common z x hx).symm, h.right, h.left⟩

theorem Crosses.swap (h : Crosses p q r D F η E) :
    Crosses q p r D (fun x => -F x) η E := by
  intro ζ hζ
  refine le_trans ?_ (h _ hζ.swap)
  unfold pairCost
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun z _ => by simp only [neg_sub_neg])

/-- Independent sampling on a retained fiber, with the first mass unchanged. -/
def joinedProduct (p q : X → ℝ) (r : X → Y) (Q : Y → ℝ) (O : Set Y) (x z : X) : ℝ :=
  if r x = r z ∧ r x ∉ O then p x * q z / Q (r x) else 0

variable {Q : Y → ℝ} {O : Set Y}

omit [Fintype X] in
theorem joinedProduct_nonneg (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hQ : ∀ y, 0 < Q y)
    (x z : X) : 0 ≤ joinedProduct p q r Q O x z := by
  unfold joinedProduct
  split
  · exact div_nonneg (mul_nonneg (hp _) (hq _)) (hQ _).le
  exact le_rfl

theorem joinedProduct_left (hQ : ∀ y, 0 < Q y) (hq : ∀ y, ∑ z with r z = y, q z = Q y)
    (x : X) : ∑ z, joinedProduct p q r Q O x z = if r x ∈ O then 0 else p x := by
  by_cases h : r x ∈ O
  · simp [joinedProduct, h]
  simp only [joinedProduct, h, not_false_eq_true, and_true, ite_false]
  simp_rw [eq_comm (a := r x)]
  rw [← sum_filter, ← sum_div, ← mul_sum, hq, mul_div_cancel_right₀ _ (hQ _).ne']

theorem joinedProduct_right (hQ : ∀ y, 0 < Q y) (hq : ∀ z, 0 ≤ q z)
    (hD : 0 ≤ D) (hp : ∀ y, y ∉ O → ∑ x with r x = y, p x ≤ D * Q y)
    (z : X) : ∑ x, joinedProduct p q r Q O x z ≤ D * q z := by
  by_cases h : r z ∈ O
  · have hzero (x : X) : joinedProduct p q r Q O x z = 0 :=
      ite_eq_right fun hx => hx.2 (hx.1.symm ▸ h)
    simp only [hzero, sum_const_zero]
    exact mul_nonneg hD (hq _)
  have he (x : X) : joinedProduct p q r Q O x z =
      if r x = r z then p x * q z / Q (r z) else 0 := by
    by_cases hx : r x = r z <;> simp [joinedProduct, hx, h]
  simp_rw [he]
  rw [← sum_filter, ← sum_div, ← sum_mul, div_le_iff₀ (hQ _), mul_right_comm D]
  exact mul_le_mul_of_nonneg_right (hp _ h) (hq _)

theorem joinedProduct_joined (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hQ : ∀ y, 0 < Q y)
    (hf : ∀ y, ∑ z with r z = y, q z = Q y) (hD : 1 ≤ D)
    (h : ∀ y, y ∉ O → ∑ x with r x = y, p x ≤ D * Q y) :
    Joined p q r D (joinedProduct p q r Q O) := by
  refine ⟨joinedProduct_nonneg hp hq hQ, ?_, ?_,
    joinedProduct_right hQ hq (zero_le_one.trans hD) h⟩
  · intro x z hx
    by_contra he
    exact hx (ite_eq_right fun hab => he hab.1)
  intro x
  rw [joinedProduct_left hQ hf]
  refine le_trans ?_ (le_mul_of_one_le_left (hp x) hD)
  split
  · exact hp x
  exact le_rfl

omit [Fintype X] in
theorem joinedProduct_swap (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x) (hQ : ∀ y, 0 < Q y)
    (x z : X) (h : log (p x / q x) - log (p z / q z) ≤ η) :
    joinedProduct p q r Q O x z ≤ exp η * joinedProduct p q r Q O z x := by
  by_cases hr : r x = r z
  · simp only [joinedProduct, hr, true_and, eq_self]
    split
    · rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (hQ _).le
      have he := exp_le_exp.mpr h
      rw [exp_sub, exp_log (div_pos (hp x) (hq x)), exp_log (div_pos (hp z) (hq z))] at he
      have hpz := hp z
      have hqx := hq x
      have hqz := hq z
      field_simp at he
      linarith only [he]
    simp
  simp [joinedProduct, hr, Ne.symm hr]

/-- Exchange the two samples in the retained fibers and charge each
failed pair only once. -/
theorem Crosses.exchange {t : ℝ} (hp : ∀ x, 0 < p x) (hq : ∀ x, 0 < q x)
    (hQ : ∀ y, 0 < Q y) (hf : ∀ y, ∑ z with r z = y, q z = Q y)
    (ht : 0 ≤ t) (htD : exp t ≤ D)
    (hO : ∀ y, y ∉ O → ∑ x with r x = y, p x ≤ exp t * Q y)
    (h : Crosses p q r D (fun x => log (p x / q x)) η E) (Γ : Finset X) :
    ∑ x ∈ Γ, p x ≤ exp (η+t) * ∑ x ∈ Γ, q x + (∑ x ∈ Γ with r x ∈ O, p x + E) := by
  let ζ := joinedProduct p q r Q O
  have hs : Joined p q r (exp t) ζ := joinedProduct_joined (fun x => (hp x).le)
    (fun x => (hq x).le) hQ hf (one_le_exp_iff.mpr ht) hO
  have hd : Joined p q r D ζ := ⟨hs.nonneg, hs.common,
    fun x => (hs.left x).trans (mul_le_mul_of_nonneg_right htD (hp x).le),
    fun z => (hs.right z).trans (mul_le_mul_of_nonneg_right htD (hq z).le)⟩
  let U (x z : X) := η < log (p x / q x) - log (p z / q z)
  have he : ∑ x ∈ Γ, ∑ z, (if U x z then ζ x z else 0) ≤ E := by
    refine le_trans ?_ (h ζ hd)
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ?_
    refine sum_nonneg fun z _ => ?_
    split
    · exact hs.nonneg x z
    exact le_rfl
  have hrow (x : X) : ∑ z, ζ x z ≤ exp (η+t) * q x +
      ∑ z, if U x z then ζ x z else 0 := by
    have hx (z : X) : ζ x z ≤ exp η * ζ z x + if U x z then ζ x z else 0 := by
      split
      · exact le_add_of_nonneg_left (mul_nonneg (exp_pos _).le (hs.nonneg z x))
      next hneg =>
        rw [add_zero]
        exact joinedProduct_swap hp hq hQ x z (le_of_not_gt hneg)
    refine (sum_le_sum fun z _ => hx z).trans ?_
    rw [sum_add_distrib, ← mul_sum, exp_add, mul_assoc]
    exact add_le_add (mul_le_mul_of_nonneg_left (hs.right x) (exp_pos _).le) le_rfl
  have hm := sum_le_sum (s := Γ) fun x _ => hrow x
  rw [sum_add_distrib, ← mul_sum] at hm
  have hsplit : ∑ x ∈ Γ, p x = (∑ x ∈ Γ, ∑ z, ζ x z) + ∑ x ∈ Γ with r x ∈ O, p x := by
    rw [sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    unfold ζ
    rw [joinedProduct_left hQ hf]
    split <;> simp
  linarith only [hsplit, hm, he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
