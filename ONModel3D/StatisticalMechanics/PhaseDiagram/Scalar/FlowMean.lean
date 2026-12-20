module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Flow
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The difference of two consecutive dyadic averages and the vanishing
of a finite-support average, continuity/scalar-variance/signal.md, lines 63–71. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Flow

open Filter
open scoped Topology
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Sparse
  (Cell site cellEquiv site_cellEquiv_symm card_cell)

def mean (g : Site →₀ ℝ) (n : ℕ) (x : Site) : ℝ :=
  total g n x / ((2:ℝ)^n)^3

theorem mean_zero (g : Site →₀ ℝ) (x : Site) : mean g 0 x = g x := by
  have h (i : Cell 0) : site 0 i = 0 := by
    funext k
    have hi := (i k).isLt
    change ((i k).val : ℤ) = 0
    simp only [pow_zero] at hi
    omega
  simp only [mean, total, h, add_zero, Finset.sum_const, Finset.card_univ, card_cell,
    pow_zero, one_pow, one_smul, div_one]

theorem tendsto_mean (g : Site →₀ ℝ) (x : Site) : Tendsto (fun n => mean g n x) atTop (𝓝 0) := by
  let M := ∑ z ∈ g.support, |g z|
  have hb (n : ℕ) : |total g n x| ≤ M := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact sum_bound n x (f := fun z => |g z|) (F := fun z => |g z|)
      (fun _ hz => Finsupp.mem_support_iff.mpr (abs_ne_zero.mp hz))
      (fun _ => abs_nonneg _) (fun _ => le_rfl)
  have ht : Tendsto (fun n : ℕ => ((2:ℝ)^n)^3) atTop atTop :=
    (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine squeeze_zero_norm (fun n => ?_) ((tendsto_const_nhds (x := M)).div_atTop ht)
  rw [mean, Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < ((2:ℝ)^n)^3)]
  exact div_le_div_of_nonneg_right (hb n) (by positivity)

private def corner (n : ℕ) (i : Cell 1) : Site := (2^n : ℕ) • site 1 i

private theorem corner_le (n : ℕ) (i : Cell 1) (d : Fin 3) :
    0 ≤ corner n i d ∧ corner n i d ≤ (2:ℤ)^n := by
  have hi : (i d).val = 0 ∨ (i d).val = 1 := by
    have := (i d).isLt
    simp only [pow_one] at this
    omega
  rcases hi with h | h <;> simp [corner, site, Pi.smul_apply, h]

private theorem split (g : Site →₀ ℝ) (x : Site) (n : ℕ) :
    total g (n+1) x = ∑ i : Cell 1, total g n (x + corner n i) := by
  have h : 1 ≤ n+1 := by omega
  have hs (G : Cell (n+1) → ℝ) :
      (∑ i, G i) = ∑ a, ∑ b, G ((cellEquiv h).symm (a,b)) :=
    (Equiv.sum_comp (cellEquiv h).symm G).symm.trans (Fintype.sum_prod_type _)
  rw [total, hs]
  simp only [site_cellEquiv_symm, Nat.add_sub_cancel, total, corner, add_assoc]
  rfl

theorem mean_step {g : Site →₀ ℝ} {S : Finset Site}
    (hs : ∀ z : Site, ∀ d : Fin 3, g z ≠ g (z + Pi.single d 1) → z ∈ S)
    (x : Site) (n : ℕ) :
    |mean g n x - mean g (n+1) x| ≤ 3 / ((2:ℝ)^n)^2 * charge g S x n := by
  have he : mean g n x - mean g (n+1) x =
      (∑ i : Cell 1, (total g n x - total g n (x + corner n i))) / ((2:ℝ)^(n+1))^3 := by
    rw [mean, mean, split, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_cell, nsmul_eq_mul, pow_succ (2:ℝ)]
    push_cast
    field_simp
    ring
  rw [he, abs_div, abs_of_pos (by positivity : 0 < ((2:ℝ)^(n+1))^3)]
  refine (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => total_shift hs x n _ (corner_le n i))) (by positivity)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, card_cell, nsmul_eq_mul, pow_succ (2:ℝ)]
  push_cast
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar.Flow
end
