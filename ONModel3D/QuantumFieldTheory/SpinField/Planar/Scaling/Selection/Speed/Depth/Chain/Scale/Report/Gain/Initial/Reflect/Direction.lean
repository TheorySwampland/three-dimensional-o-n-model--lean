module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! On a retained ring draw a comparison record from the normalized
common mass. Only the original endpoint needs the one-sided test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] {p q F : X → ℝ} {r : X → Y}
    {G H : X → Prop} {η E δ : ℝ}

/-- The cost under the first law of a positive deviation on a
retained report, before any exceptional records are removed. -/
def deviation (p : X → ℝ) (r : X → Y) (O : Set Y) (G : X → Prop) (F : X → ℝ)
    (t : ℝ) : ℝ :=
  ∑ x with r x ∉ O ∧ G x ∧ t < F x, p x

theorem Guarded.upper (h : Guarded p q r 4 G F η E)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x) (hr : ∀ y, 0 < marginal r p y)
    (hh : ∀ x, H x → G x ∧ |F x| ≤ δ) :
    deviation p r (poor p q r H) G F (δ+η) ≤ E := by
  let O := poor p q r H
  let w := common p q H
  let Q (y : Y) := if y ∈ O then (1:ℝ) else marginal r w y
  let U (x : X) := r x ∉ O ∧ G x ∧ δ+η < F x
  let u (x : X) := if U x then p x else 0
  let ζ := joinedProduct u w r Q O
  have hw (x : X) : 0 ≤ w x := common_nonneg hp hq x
  have hu (x : X) : 0 ≤ u x := by
    unfold u
    split
    · exact hp x
    exact le_rfl
  have hle (x : X) : u x ≤ p x := by
    unfold u
    split
    · exact le_rfl
    exact hp x
  have ho (y : Y) (hy : y ∉ O) : marginal r p y ≤ 4 * Q y := by
    rw [show Q y = marginal r w y from ite_eq_right hy]
    exact (le_max_left _ (marginal r q y)).trans (le_of_not_gt hy)
  have hQ (y : Y) : 0 < Q y := by
    by_cases hy : y ∈ O
    · exact one_pos.trans_eq (ite_eq_left hy).symm
    linarith only [ho y hy, hr y]
  have hrow (x : X) : ∑ z, ζ x z = u x := by
    by_cases hx : U x
    · have ht : r x ∉ O := hx.1
      unfold ζ joinedProduct
      simp only [ht, not_false_eq_true, and_true]
      simp_rw [eq_comm (a := r x)]
      rw [← sum_filter, ← sum_div, ← mul_sum]
      change u x * marginal r w (r x) / Q (r x) = _
      rw [← show Q (r x) = marginal r w (r x) from ite_eq_right ht,
        mul_div_cancel_right₀ _ (hQ _).ne']
    have hu₀ : u x = 0 := ite_eq_right hx
    simp [ζ, joinedProduct, hu₀]
  have hζ : Joined p q r 4 ζ := by
    refine ⟨joinedProduct_nonneg hu hw hQ, ?_, ?_, ?_⟩
    · intro x z hx
      by_contra he
      exact hx (ite_eq_right fun e => he e.1)
    · intro x
      rw [hrow]
      exact (hle x).trans (le_mul_of_one_le_left (hp x) (by norm_num))
    intro z
    have h₁ (y : Y) (hy : y ∉ O) : ∑ x with r x = y, u x ≤ 4 * Q y :=
      (sum_le_sum fun x _ => hle x).trans (ho y hy)
    exact (joinedProduct_right hQ hw (by norm_num : (0:ℝ) ≤ 4) h₁ z).trans
      (mul_le_mul_of_nonneg_left (common_le hq z) (by norm_num))
  have hkeep (x z : X) (hn : ζ x z ≠ 0) : U x ∧ H z := by
    constructor
    · by_contra he
      have hx : u x = 0 := ite_eq_right he
      exact hn (by simp [ζ, joinedProduct, hx])
    by_contra he
    have hz : w z = 0 := ite_eq_right he
    exact hn (by simp [ζ, joinedProduct, hz])
  have hhit (x z : X) (hn : ζ x z ≠ 0) : η < F x - F z := by
    obtain ⟨hx, hz⟩ := hkeep x z hn
    linarith only [hx.2.2, (le_abs_self _).trans (hh z hz).2]
  refine le_trans (le_of_eq ?_) (h ζ hζ fun x z hn =>
    ⟨(hkeep x z hn).1.2.1, (hh z (hkeep x z hn).2).1⟩)
  unfold deviation pairCost
  rw [sum_filter]
  refine sum_congr rfl fun x _ => (hrow x).symm.trans ?_
  refine sum_congr rfl fun z _ => ?_
  by_cases hn : ζ x z = 0
  · simp only [hn, ite_self]
  exact (ite_eq_left (hhit x z hn)).symm

theorem Guarded.directions (h : Guarded p q r 4 G F η E)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hrp : ∀ y, 0 < marginal r p y) (hrq : ∀ y, 0 < marginal r q y)
    (hh : ∀ x, H x → G x ∧ |F x| ≤ δ) :
    deviation p r (poor p q r H) G F (δ+η) ≤ E ∧
      deviation q r (poor p q r H) G (fun x => -F x) (δ+η) ≤ E := by
  refine ⟨h.upper hp hq hrp hh, ?_⟩
  rw [poor_swap]
  exact h.swap.upper hq hp hrq (fun x hx =>
    ⟨(hh x hx).1, (abs_neg _).trans_le (hh x hx).2⟩)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
