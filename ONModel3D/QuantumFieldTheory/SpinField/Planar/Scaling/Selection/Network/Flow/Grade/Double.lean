module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Envelope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Small finite changes preserve exponential decay with a doubled rate. Smallness depends on the changed columns alone, uniformly in the two test labels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb

open scoped RealInnerProductSpace
open Finset

variable {ι α : Type} [Fintype ι] {a b : ι → α} {W : α → α → ℝ}
    {r : ℝ} {ε : ι → ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
    {A B : Cut.Mark E K} {x : α → E}

theorem Change.decay (h : Change A B x a b ε) (hr : 0 < r) (hw : ∀ s t, 0 ≤ W s t)
    (he : ∀ j, |ε j| ≤ r / mass W a b)
    (hA : ∀ s t n, ‖⟪x s,A.chain n (x t)⟫‖ ≤ W s t * r^n)
    (s t : α) (n : ℕ) :
    ‖⟪x s,B.chain n (x t)⟫‖ ≤ bound W a b s t * (2*r)^n := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    rw [h.scalar,← convolution r n,mul_add,mul_sum]
    refine (norm_add_le _ _).trans (add_le_add
      ((hA _ _ n).trans (mul_le_mul_of_nonneg_right (le_bound hw _ _ _ _) (pow_pos hr _).le))
      ((norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)))
    have hl : n-1-k < n := by have := mem_range.mp hk; omega
    have h₀ : 0 ≤ (2*r)^(n-1-k) * r^k := by positivity
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j, |ε j| * bound W a b (b j) t * W s (a j) * ((2*r)^(n-1-k) * r^k) := by
        refine sum_le_sum fun j _ => ?_
        rw [norm_mul,norm_mul,Real.norm_eq_abs (ε j)]
        refine (mul_le_mul (mul_le_mul_of_nonneg_left (ih _ hl (b j)) (abs_nonneg _))
          (hA s (a j) k) (norm_nonneg _) (mul_nonneg (abs_nonneg _)
            (mul_nonneg (bound_nonneg hw _ _ _ _) (by positivity)))).trans_eq ?_
        ring
      _ ≤ (bound W a b s t * r) * ((2*r)^(n-1-k) * r^k) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (contract hw hr he s t) h₀
      _ = _ := by rw [pow_succ r k]; ring

open Filter
open scoped Topology

variable {I : Type*} {l : Filter I} {δ : I → ι → ℝ}

theorem eventually_small (hr : 0 < r) (hw : ∀ s t, 0 ≤ W s t)
    (a b : ι → α) (h : ∀ j, Tendsto (fun i => δ i j) l (𝓝 0)) :
    ∀ᶠ i in l, ∀ j, |δ i j| ≤ r / mass W a b := by
  refine eventually_all.mpr fun j => ?_
  exact ((h j).abs.eventually_lt_const (by
    rw [abs_zero]; exact div_pos hr (mass_pos hw a b))).mono fun _ hi => hi.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Perturb
end
