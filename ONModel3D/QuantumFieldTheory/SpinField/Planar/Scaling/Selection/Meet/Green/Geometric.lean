module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green.Window
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Summable modes and the center segment in a two-sided
exponential weight, for arbitrary finite subsets of the axis. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green

open Asymptotics Real Filter Finset
open scoped Topology

variable {γ ρ : ℝ}

theorem geometric (hγ : 0 < γ) {S : Finset ℤ} {d : ℤ → ℕ}
    (hi : Set.InjOn d S) :
    ∑ j ∈ S, exp (-γ * d j) ≤ 1 / (1 - exp (-γ)) := by
  let T := S.image d
  let N := T.sup id + 1
  have hT : T ⊆ Ico 0 N := by
    intro j hj
    exact mem_Ico.mpr ⟨Nat.zero_le _,Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)⟩
  have he : ∑ j ∈ S, exp (-γ * d j) = ∑ k ∈ T, exp (-γ) ^ k := by
    rw [show T = S.image d from rfl, sum_image hi]
    refine sum_congr rfl fun j _ => ?_
    rw [← Real.exp_natCast_mul, mul_comm]
  rw [he]
  refine (sum_le_sum_of_subset_of_nonneg hT fun _ _ _ => pow_nonneg (exp_pos _).le _).trans ?_
  simpa only [pow_zero] using geom_sum_Ico_le_of_lt_one (m := 0) (n := N) (exp_pos (-γ)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))

def sumCost (γ : ℝ) := 2 * (1 / (1 - exp (-γ)))

theorem sumCost_pos (hγ : 0 < γ) : 0 < sumCost γ :=
  mul_pos (by norm_num) (one_div_pos.mpr (sub_pos.mpr
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hγ))))

theorem sum_both (hγ : 0 < γ) (S : Finset ℤ) (d : ℤ → ℕ) (p : ℤ → Prop) [DecidablePred p]
    (h₁ : Set.InjOn d (S.filter p)) (h₂ : Set.InjOn d (S.filter (fun i => ¬p i))) :
    ∑ j ∈ S, exp (-γ * d j) ≤ sumCost γ := by
  rw [← sum_filter_add_sum_filter_not S p, sumCost, two_mul]
  exact add_le_add (geometric hγ h₁) (geometric hγ h₂)

/-- The discounted tail of a stable or unstable mode. -/
theorem decaying (hγ : 0 ≤ γ) (hρ : γ < ρ) (S : Finset ℤ) (i : ℤ) :
    ∑ j ∈ S, exp (-ρ * (j-i).natAbs) * discount γ j ≤ sumCost (ρ-γ) * discount γ i := by
  have he : ∑ j ∈ S, exp (-(ρ-γ) * (j-i).natAbs) ≤ sumCost (ρ-γ) := by
    apply sum_both (sub_pos.mpr hρ) S _ (fun j => i ≤ j)
    all_goals
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      dsimp at hxy
      omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (discount_pos _ _).le)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [discount, discount, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have hj : (j.natAbs:ℝ) ≤ (j-i).natAbs + (i.natAbs:ℝ) := by
    exact_mod_cast (show j.natAbs ≤ (j-i).natAbs + i.natAbs by omega)
  linarith only [mul_le_mul_of_nonneg_left hj hγ]

/-- The center mode is allowed to accumulate from the origin up to
the current layer, with no pointwise decay on this segment. -/
theorem accumulated (hγ : 0 < γ) (S : Finset ℤ) (i : ℤ) :
    ∑ j ∈ S, (if j.natAbs ≤ i.natAbs then (1:ℝ) else 0) * discount γ j ≤
      sumCost γ * discount γ i := by
  let T := S.filter (fun j => j.natAbs ≤ i.natAbs)
  have he : ∑ j ∈ T, exp (-γ * ((i.natAbs - j.natAbs : ℕ) : ℝ)) ≤ sumCost γ := by
    apply sum_both hγ T _ (fun j => 0 ≤ j)
    all_goals
      intro x hx y hy hxy
      have hx' := (mem_filter.mp hx).2
      have hy' := (mem_filter.mp hy).2
      have hx₀ := (mem_filter.mp (mem_filter.mp hx).1).2
      have hy₀ := (mem_filter.mp (mem_filter.mp hy).1).2
      dsimp at hxy
      omega
  refine le_trans ?_ (mul_le_mul_of_nonneg_right he (discount_pos _ _).le)
  simp only [ite_mul, one_mul, zero_mul, ← sum_filter]
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [discount, discount, ← Real.exp_add, Real.exp_le_exp, Nat.cast_sub (mem_filter.mp hj).2]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Green
