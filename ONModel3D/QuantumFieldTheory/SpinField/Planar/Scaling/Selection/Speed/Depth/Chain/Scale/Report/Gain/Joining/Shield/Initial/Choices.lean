module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.Degree
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Product.Attach
import Mathlib.Tactic.Positivity

/-! Sum over the actual occupied sites of the initial expansion.
Every far component must meet the near zone. Each such component
is paid by the same attachment estimate as later layers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open Real (exp)

variable {I : Type} {S R : Finset I} {E : I → Finset I} {n D : ℕ} {x r : ℝ}

theorem site_budget (hx : 0 ≤ x) (hl : exp (2*x*D) ≤ 2)
    (he : ∀ i ∈ S, (E i).card ≤ D) (hr : R.card ≤ D*n) :
    ∑ V ∈ S.powerset with Attached E R V, x^V.card ≤ exp (2*x*D*n) := by
  have h (i : I) (hi : i ∈ S) :
      x * exp (∑ _ ∈ E i, 2*x) ≤ 2*x := by
    rw [sum_const,nsmul_eq_mul,mul_comm ((E i).card:ℝ),mul_comm x (exp _)]
    exact mul_le_mul_of_nonneg_right
      ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (he i hi))
        (by positivity))).trans hl) hx
  have hu := attached_bound (w := fun _ => x) (p := fun _ => 2*x)
    (fun _ => hx) (fun _ => by positivity) h R
  simp only [attached,prod_const,sum_const,nsmul_eq_mul] at hu
  refine hu.trans (Real.exp_le_exp.mpr ?_)
  rw [mul_comm ((S ∩ R).card:ℝ),mul_assoc (2*x)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact_mod_cast (card_le_card (show S ∩ R ⊆ R from inter_subset_right)).trans hr

def initialRate (r : ℝ) (D : ℕ) := multiplier*r + 2*(multiplier*r)*D

theorem degree_price (hr : 0 ≤ r) (hs : multiplier*r ≤ 1)
    (hl : exp (2*(multiplier*r)*D) ≤ 2) (he : ∀ i ∈ S, (E i).card ≤ D)
    (hn : R.card ≤ D*n) (u v l : ℕ) (f : Finset I → ℝ)
    (hf : ∀ V ∈ S.powerset, Attached E R V →
      f V = 0 ∨ (V.card ≤ v+l ∧ f V ≤ degree n u v l V.card r)) :
    ∑ V ∈ S.powerset with Attached E R V, f V ≤
      (1/2:ℝ)^(u+v+l) * exp (initialRate r D * n) := by
  have hm := multiplier_pos
  rw [initialRate,add_mul,Real.exp_add,← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (site_budget (by positivity) hl he hn)
    (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun V hV => ?_
  rcases hf V (mem_filter.mp hV).1 (mem_filter.mp hV).2 with h|⟨hc,h⟩
  · rw [h]; positivity
  exact h.trans (degree_bound hc hr hs)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
