module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Choices
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Expansion
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-! After deleting vacuum components, reserve one exponential for
later layers at every newly occupied site. Summing over the three
independent degrees costs a fixed factor for every truncation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Real (exp)

namespace Initial

variable {I : Type} {S R : Finset I} {E : I → Finset I} {n D : ℕ} {r t B : ℝ}

theorem box_sum (N : ℕ) {f : ℕ → ℕ → ℕ → ℝ} (hB : 0 ≤ B)
    (hf : ∀ u v l, f u v l ≤ (1/2)^(u+v+l) * B) :
    ∑ u ∈ range N, ∑ v ∈ range N, ∑ l ∈ range N, f u v l ≤ 8 * B := by
  let s := ∑ i ∈ range N, (1/2:ℝ)^i
  have hs : s ≤ 2 := sum_geometric_two_le N
  have hn : 0 ≤ s := sum_nonneg (fun _ _ => by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show s*s*s ≤ 8 by
      rw [← sq,← pow_succ]
      exact (pow_le_pow_left₀ hn hs 3).trans_eq (by norm_num)) hB)
  unfold s
  simp only [sum_mul,mul_sum]
  exact sum_le_sum fun u _ => sum_le_sum fun v _ => sum_le_sum fun l _ => by
    exact (hf u v l).trans_eq (by simp only [pow_add,mul_comm,mul_assoc])

def total (E : I → Finset I) (R S : Finset I) (N : ℕ)
    (f : ℕ → ℕ → ℕ → Finset I → ℝ) :=
  ∑ u ∈ range N, ∑ v ∈ range N, ∑ l ∈ range N,
    ∑ V ∈ S.powerset with Attached E R V, f u v l V

theorem charge (hr : 0 ≤ r) (hs : multiplier*r ≤ 1)
    (hl : exp (2*(multiplier*r)*D) ≤ 2) (he : ∀ i ∈ S, (E i).card ≤ D)
    (hn : R.card ≤ D*n) (hB : 0 ≤ B) (ht : t ≤ 1)
    (N : ℕ) (f y : ℕ → ℕ → ℕ → Finset I → ℝ)
    (hf : ∀ u v l, ∀ V ∈ S.powerset, Attached E R V →
      f u v l V = 0 ∨ (V.card ≤ v+l ∧
        |f u v l V| * exp V.card ≤ degree n u v l V.card r ∧
        Expansion B (n+V.card) t (y u v l V))) :
    total E R S N (fun u v l V => |f u v l V| * |y u v l V|) ≤
      8 * B * exp ((initialRate r D + t)*n) := by
  rw [add_mul,Real.exp_add,mul_assoc 8,mul_left_comm B]
  unfold total
  refine box_sum N (by positivity) ?_
  intro u v l
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (degree_price hr hs hl he hn u v l (fun V => |f u v l V| * exp V.card) ?_)
      (by positivity))
  · rw [sum_mul]
    refine sum_le_sum fun V hV => ?_
    rcases hf u v l V (mem_filter.mp hV).1 (mem_filter.mp hV).2 with h|⟨_,_,hy⟩
    · simp [h]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (hy.bound hB).trans ?_
    rw [mul_left_comm,← Real.exp_add,Nat.cast_add,mul_add,add_comm (V.card:ℝ)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (add_le_add le_rfl (mul_le_of_le_one_left (Nat.cast_nonneg _) ht))) hB
  intro V hV ha
  rcases hf u v l V hV ha with h|⟨hc,hf,_⟩
  · exact Or.inl (by simp [h])
  exact Or.inr ⟨hc,hf⟩

end Initial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
