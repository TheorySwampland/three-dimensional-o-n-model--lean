module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Cascade
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pay for arbitrary runs of the ordinary reverse transition between positive derivative orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset Real

variable {k d n t : ℕ} {E C : ℝ} {u : ℕ → ℕ → ℝ}

theorem discounted {ω : ℝ} (hE : 0 ≤ E) (hC : 0 ≤ C)
    (h : ∀ i ≤ k, ∀ j ≤ n, ∀ B : ℝ, 0 ≤ B →
      (∀ l < i, ∀ s < j, u l s ≤ B * exp (-(ω*s))) →
      u i j ≤ E * exp (-(ω*j)) +
        ∑ s ∈ range j, C * exp (-(ω*((j-(s+1):ℕ):ℝ))) * (B * exp (-(ω*s))))
    (hd : d ≤ k) (ht : t ≤ n) :
    u d t ≤ E * (1 + C * exp ω * n)^d * exp (-(ω*t)) := by
  let v (i j : ℕ) := u i j * exp (ω*j)
  suffices hv : v d t ≤ E * (1 + C * exp ω * n)^d by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact hv
  refine cascade hE (mul_nonneg hC (exp_pos ω).le) ?_ hd ht
  intro i hi j hj B hB hb
  have he := h i hi j hj B hB (fun l hl s hs => by
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    exact hb l hl s hs)
  refine (mul_le_mul_of_nonneg_right he (exp_pos (ω*j)).le).trans_eq ?_
  rw [add_mul,sum_mul,mul_assoc E,← exp_add,neg_add_cancel,exp_zero,mul_one]
  have hm : ∀ s ∈ range j, C * exp (-(ω*((j-(s+1):ℕ):ℝ))) * (B * exp (-(ω*s))) *
      exp (ω*j) = C * exp ω * B := by
    intro s hs
    rw [Nat.cast_sub (mem_range.mp hs),Nat.cast_succ]
    have h₁ : exp (-(ω*((j:ℝ)-(s+1)))) * exp (-(ω*s)) * exp (ω*j) = exp ω := by
      rw [← exp_add,← exp_add]
      congr 1
      ring
    calc
      _ = C * B * (exp (-(ω*((j:ℝ)-(s+1)))) * exp (-(ω*s)) * exp (ω*j)) := by ring
      _ = _ := by rw [h₁]; ring
  rw [sum_congr rfl hm,sum_const,card_range,nsmul_eq_mul]
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
