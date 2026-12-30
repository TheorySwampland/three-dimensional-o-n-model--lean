module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Direction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Reliable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! From the matched-pair estimate to a single-report comparison.
The large exceptional set reads only the outer report. The remaining
exceptional set is charged under the sum of the full laws. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

open Finset
open scoped Classical

variable {X Y : Type*} [Fintype X] {p q S : X → ℝ} {r : X → Y}
    {G H : X → Prop} {η E δ : ℝ}

/-- Pass from the exceptional mass in either direction to a common
exceptional set charged under the sum of the two laws. -/
private theorem directions_mass (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    {O : Set Y} {t : ℝ}
    (h₁ : deviation p r O G (fun x => Real.log (p x / q x) - S x) t ≤ E)
    (h₂ : deviation q r O G (fun x => -(Real.log (p x / q x) - S x)) t ≤ E) :
    ∃ N : Set X, (∑ x with x ∈ N, (p x + q x)) ≤ 6 * E ∧
      ∀ x, G x → r x ∉ O → x ∉ N → Reliable (p x) (q x) (S x) t := by
  let N := {x | G x ∧ r x ∉ O ∧ ¬ Reliable (p x) (q x) (S x) t}
  refine ⟨N, ?_, fun x hg ho hn => by
    by_contra h
    exact hn ⟨hg, ho, h⟩⟩
  let f (x : X) := Real.log (p x / q x) - S x
  let U (x : X) := r x ∉ O ∧ G x ∧ t < f x
  let V (x : X) := r x ∉ O ∧ G x ∧ t < -f x
  let a (x : X) := if U x then p x else 0
  let b (x : X) := if V x then q x else 0
  have ha : ∑ x, a x ≤ E := by simpa only [deviation, sum_filter] using h₁
  have hb : ∑ x, b x ≤ E := by simpa only [deviation, sum_filter] using h₂
  have hc (x : X) : (@ite ℝ (x ∈ N) (Classical.propDecidable _) (p x + q x) 0) ≤ 3 * (a x + b x) := by
    have ha' : 0 ≤ a x := by unfold a; split; exact hp x; exact le_rfl
    have hb' : 0 ≤ b x := by unfold b; split; exact hq x; exact le_rfl
    split
    next hx =>
      obtain ⟨hg, ho, hn⟩ := hx
      by_cases hl : q x ≤ 2*p x → f x ≤ t
      · have hr : ¬(p x ≤ 2*q x → -f x ≤ t) := fun he => hn ⟨hl, he⟩
        have hq' : p x ≤ 2*q x := not_not.mp fun hh => hr fun he => False.elim (hh he)
        have he : b x = q x := ite_eq_left ⟨ho, hg, lt_of_not_ge fun e => hr (fun _ => e)⟩
        linarith only [he, hq', ha']
      have hp' : q x ≤ 2*p x := not_not.mp fun hh => hl fun he => False.elim (hh he)
      have he : a x = p x := ite_eq_left ⟨ho, hg, lt_of_not_ge fun e => hl (fun _ => e)⟩
      linarith only [he, hp', hb']
    exact mul_nonneg (by norm_num) (add_nonneg ha' hb')
  rw [sum_filter]
  refine (sum_le_sum fun x _ => hc x).trans ?_
  rw [← mul_sum, sum_add_distrib]
  linarith only [ha, hb]

theorem Guarded.reliable [Fintype Y]
    (h : Guarded p q r 4 G (fun x => Real.log (p x / q x) - S x) η E)
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 ≤ q x)
    (hrp : ∀ y, 0 < marginal r p y) (hrq : ∀ y, 0 < marginal r q y)
    (hh : ∀ x, H x → G x ∧ |Real.log (p x / q x) - S x| ≤ δ)
    (hH : ∀ x, H x → p x ≤ 2*q x ∧ q x ≤ 2*p x) :
    ∃ (O : Set Y) (N : Set X),
      (∑ x with r x ∈ O, (p x + q x)) ≤ 4 * ∑ x with ¬ H x, (p x + q x) ∧
      (∑ x with x ∈ N, (p x + q x)) ≤ 6 * E ∧
      ∀ x, G x → r x ∉ O → x ∉ N → Reliable (p x) (q x) (S x) (δ+η) := by
  obtain ⟨h₁,h₂⟩ := h.directions hp hq hrp hrq hh
  obtain ⟨N,hn,ht⟩ := directions_mass (S := S) hp hq h₁ h₂
  exact ⟨poor p q r H, N, poor_mass hp hq hH r, hn, ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
