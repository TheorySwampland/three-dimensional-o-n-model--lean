module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Root
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Finite

/-! Pay the cost of all later retained cells from the spare exponential
on each new attachment. Only the number of initial sites multiplies
the sum of the per-layer rates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier

open Finset MeasureTheory
open scoped Classical

open Real (exp)
open UniqueCFT.Report (Law)

namespace Letter

/-- A sequence of finite expansions after the per-layer vacuum
factors have been removed. The terminal comparison is made only at
the end of the sequence. -/
inductive Expansion (B : ℝ) : ℕ → ℝ → ℝ → Prop
  | terminal {n : ℕ} {x : ℝ} (hx : |x| ≤ B) : Expansion B n 0 x
  | next {I : Type} {S R : Finset I} {E : I → Finset I}
      {w : I → ℝ} {m : I → ℕ} {v r t x : ℝ} {n : ℕ} {y : Finset I → ℝ}
      (hw : ∀ i, 0 ≤ w i) (ha : Anchored S R E w m v (r*n))
      (ht : t ≤ 1)
      (h : |x| ≤ ∑ V ∈ S.powerset with Attached E R V, (∏ i ∈ V, w i) * |y V|)
      (rest : ∀ V ∈ S.powerset, Attached E R V →
        Expansion B (n + ∑ i ∈ V, m i) t (y V)) :
      Expansion B n (r+t) x

theorem Expansion.bound {B t x : ℝ} {n : ℕ} (hB : 0 ≤ B)
    (h : Expansion B n t x) : |x| ≤ B * exp (t*n) := by
  induction h with
  | terminal hx => simpa using hx
  | @next I S R E w m v r t x n y hw ha ht h _ ih =>
    let V := S.powerset.filter (Attached E R)
    calc
      _ ≤ _ := h
      _ ≤ ∑ U ∈ V, (∏ i ∈ U, w i) * exp ((∑ i ∈ U, m i : ℕ) : ℝ) *
          (B * exp (t*n)) := by
        refine sum_le_sum fun U hU => ?_
        obtain ⟨hs,hc⟩ := mem_filter.mp hU
        have h₁ := ih U hs hc
        have hn := Nat.cast_nonneg (α := ℝ) (∑ i ∈ U, m i)
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left (h₁.trans ?_) (prod_nonneg fun i _ => hw i)
        rw [mul_left_comm,← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hB
        rw [Real.exp_le_exp,Nat.cast_add,mul_add,add_comm]
        exact add_le_add (mul_le_of_le_one_left hn ht) le_rfl
      _ ≤ exp (r*n) * (B * exp (t*n)) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (ha.price hw) (mul_nonneg hB (Real.exp_pos _).le)
      _ = _ := by rw [mul_left_comm,← Real.exp_add,add_mul]

theorem Power.of_expansion {A : Type} [Fintype A] {p q : Law A} {B χ u : ℝ}
    (hB : 0 ≤ B)
    (h : ∀ g : A → ℝ, (∀ a, g a ∈ Set.Icc 0 1) →
      ∃ (n : ℕ) (t : ℝ), t*n ≤ u ∧ Expansion (B * (q.mean g)^χ) n t (p.mean g)) :
    Power p q (B * exp u) χ := by
  intro g hg
  obtain ⟨n,t,ht,he⟩ := h g hg
  have hn := Real.rpow_nonneg (q.mean_nonneg fun a => (hg a).1) χ
  have hc := mul_nonneg hB hn
  refine (le_abs_self _).trans ((he.bound hc).trans ?_)
  rw [mul_right_comm B]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hB) hn

end Letter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier
end
