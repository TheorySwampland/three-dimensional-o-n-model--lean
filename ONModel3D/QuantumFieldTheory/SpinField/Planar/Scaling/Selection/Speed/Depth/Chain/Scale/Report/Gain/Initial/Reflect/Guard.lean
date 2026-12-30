module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Pair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Restrict matched samples to a local test. A subsequent change
of the reading costs just the variation on matched pairs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] {p q : X → ℝ} {r : X → Y} {D η E : ℝ}
    {G : X → Prop} {F : X → ℝ} {ξ : X → X → ℝ}

/-- A one-sided comparison requiring the same test at each endpoint. -/
def Guarded (p q : X → ℝ) (r : X → Y) (D : ℝ) (G : X → Prop) (F : X → ℝ) (η E : ℝ) :
    Prop :=
  ∀ ξ, Joined p q r D ξ → (∀ x z, ξ x z ≠ 0 → G x ∧ G z) →
    pairCost ξ (fun x z => η < F x - F z) ≤ E

theorem pairCost_le (h : ∀ x z, 0 ≤ ξ x z) {U V : X → X → Prop}
    (hu : ∀ x z, ξ x z ≠ 0 → U x z → V x z) : pairCost ξ U ≤ pairCost ξ V := by
  refine sum_le_sum fun x _ => sum_le_sum fun z _ => ?_
  by_cases hx : ξ x z = 0
  · simp [hx]
  by_cases he : U x z
  · simp [he, hu x z hx he]
  simp only [ite_eq_right he]
  split
  · exact h x z
  exact le_rfl

theorem pairCost_union (h : ∀ x z, 0 ≤ ξ x z) {U V W : X → X → Prop}
    (hu : ∀ x z, ξ x z ≠ 0 → U x z → V x z ∨ W z x) :
    pairCost ξ U ≤ pairCost ξ V + pairCost (fun x z => ξ z x) W := by
  unfold pairCost
  rw [sum_comm (f := fun x z => if W x z then ξ z x else 0), ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hx : ξ x z = 0
  · simp [hx]
  have hn := h x z
  by_cases he : U x z
  · rw [ite_eq_left he]
    rcases hu x z hx he with hv | hw
    · rw [ite_eq_left hv]
      exact le_add_of_nonneg_right (by split <;> first | assumption | exact le_rfl)
    rw [ite_eq_left hw]
    exact le_add_of_nonneg_left (by split <;> first | assumption | exact le_rfl)
  rw [ite_eq_right he]
  exact add_nonneg (by split <;> first | assumption | exact le_rfl)
    (by split <;> first | assumption | exact le_rfl)

theorem Guarded.change (h : Guarded p q r D G F η E) {G' : X → Prop} {F' : X → ℝ} {η' : ℝ}
    (hg : ∀ x, G' x → G x)
    (hf : ∀ x z, r x = r z → G' x → G' z → F x - F z ≤ η → F' x - F' z ≤ η') :
    Guarded p q r D G' F' η' E := by
  intro ζ hζ hG
  refine le_trans ?_ (h ζ hζ fun x z ht =>
    ⟨hg x (hG x z ht).1, hg z (hG x z ht).2⟩)
  exact pairCost_le hζ.nonneg fun x z ht hu =>
    lt_of_not_ge fun he => hu.not_ge (hf x z (hζ.common x z ht) (hG x z ht).1 (hG x z ht).2 he)

theorem Guarded.swap (h : Guarded p q r D G F η E) :
    Guarded q p r D G (fun x => -F x) η E := by
  intro ζ hζ hG
  refine le_trans ?_ (h _ hζ.swap fun x z hx => (hG z x hx).symm)
  unfold pairCost
  rw [sum_comm]
  exact le_of_eq (sum_congr rfl fun x _ => sum_congr rfl fun z _ => by simp only [neg_sub_neg])

theorem Joined.trim (h : Joined p q r D ξ) (G : X → Prop) :
    Joined p q r D (fun x z => if G x ∧ G z then ξ x z else 0) := by
  have hl (x z : X) : (if G x ∧ G z then ξ x z else 0) ≤ ξ x z := by
    split
    · exact le_rfl
    exact h.nonneg x z
  refine ⟨?_, ?_, fun x => (sum_le_sum fun z _ => hl x z).trans (h.left x),
    fun z => (sum_le_sum fun x _ => hl x z).trans (h.right z)⟩
  · intro x z
    split
    · exact h.nonneg x z
    exact le_rfl
  intro x z hx
  exact h.common x z fun e => hx (by simp [e])

theorem Guarded.release (h : Guarded p q r D G F η E) {B : ℝ}
    (hD : 0 ≤ D) (hb : (∑ x with ¬ G x, p x) + (∑ x with ¬ G x, q x) ≤ B) :
    Crosses p q r D F η (E + D * B) := by
  intro ζ hζ
  let U (x z : X) := η < F x - F z
  let t (x z : X) := if G x ∧ G z then ζ x z else 0
  have ht : pairCost t U ≤ E := h t (hζ.trim G)
    fun x z hx => by
      by_contra he
      exact hx (ite_eq_right he)
  have he (x z : X) : (if U x z then ζ x z else 0) ≤ (if U x z then t x z else 0) +
      ((if ¬ G x then ζ x z else 0) + (if ¬ G z then ζ x z else 0)) := by
    have hn := hζ.nonneg x z
    by_cases hx : G x <;> by_cases hz : G z <;> by_cases hu : U x z <;>
      simp [t, hx, hz, hu] <;> linarith only [hn]
  have hx : (∑ x, ∑ z, if ¬ G x then ζ x z else 0) ≤ D * ∑ x with ¬ G x, p x := by
    rw [mul_sum, sum_filter]
    refine sum_le_sum fun x _ => ?_
    by_cases hv : G x
    · simp [hv]
    simpa only [hv, not_false_eq_true, ite_true] using hζ.left x
  have hz : (∑ x, ∑ z, if ¬ G z then ζ x z else 0) ≤ D * ∑ z with ¬ G z, q z := by
    rw [sum_comm, mul_sum, sum_filter]
    refine sum_le_sum fun z _ => ?_
    by_cases hv : G z
    · simp [hv]
    simpa only [hv, not_false_eq_true, ite_true] using hζ.right z
  refine le_trans (sum_le_sum fun x _ => sum_le_sum fun z _ => he x z) ?_
  simp only [sum_add_distrib]
  refine add_le_add ht ((add_le_add hx hz).trans ?_)
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left hb hD

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
