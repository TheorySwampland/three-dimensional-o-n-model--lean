module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Count.Scale

/-! Simultaneous exponential tilting on an arbitrary finite set of terminal bonds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count

open Finset PhaseDiagram
open Leaf (Side)
open Five.Angular (Flow)
open scoped Classical

variable {V E : Type} [Fintype V] [Fintype E] {m : ℕ}
  {k : Side E → ℝ} {c : Chain.Step E m → ℝ} {B L K : ℝ}

def select (S : Finset (Side E)) (L : ℝ) (i : Side E) : ℝ :=
  if i ∈ S then L else 0

def term (B L : ℝ) (n : Flow (Side E)) (i : Side E) :=
  Real.exp ((Arrow.total n i : ℝ) * L - L * B / 96)

theorem prod_term (S : Finset (Side E)) (B L : ℝ) (n : Flow (Side E)) :
    ∏ i ∈ S, term B L n i = Real.exp (Arrow.load (select S L) n) /
      Real.exp (∑ _ ∈ S, L * B / 96) := by
  rw [← Real.exp_sub, Arrow.load]
  simp only [select, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← sum_sub_distrib, Real.exp_sum]
  rfl

theorem local_moment (u v : E → V) (hk : 0 ≤ k) (hc : 0 ≤ c)
    (hL : 0 < L) (hr : ∀ i, k i ≤ K) (hK : K * Real.exp L ≤ L * B / 192)
    (S : Finset (Side E)) :
    ∃ A : ℝ, HasSum (fun n => Chain.law u v k c 0 n * ∏ i ∈ S, term B L n i) A ∧
      A ≤ ∏ _ ∈ S, Real.exp (-(L * B / 192)) := by
  have hw := (hasSum_scale u v k hc 0 (select S L)).div_const
    (Real.exp (∑ _ ∈ S, L * B / 96))
  refine ⟨_, hw.congr_fun fun n => by rw [prod_term, ← mul_div_assoc], ?_⟩
  have hl : 0 ≤ select S L := by
    intro i
    change 0 ≤ if i ∈ S then L else 0
    split <;> [exact hL.le; exact le_rfl]
  refine (div_le_div_of_nonneg_right (ratio_scale u v hk hc hl) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_sub, ← Real.exp_sum, Real.exp_le_exp]
  simp only [select, apply_ite Real.exp, Real.exp_zero, ite_sub, sub_self, mul_ite, mul_zero,
    ← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  linarith only [mul_le_mul_of_nonneg_right (hr i) (Real.exp_pos L).le,
    show 0 ≤ k i from hk i, hK]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Count
end
