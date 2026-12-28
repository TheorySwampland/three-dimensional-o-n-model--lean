module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Definition
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Geometric weights on the integer logarithmic mesh. A row has mass
at most four times the width of a peak, uniformly in the small rate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak

open Finset Real

def weight (ν s t : ℝ) : ℝ := exp (-ν * |s - t|)

def mass (ν : ℝ) : ℝ := 2 * (1 - exp (-ν))⁻¹

variable {ν : ℝ}

theorem weight_pos (ν s t : ℝ) : 0 < weight ν s t := exp_pos _

theorem weight_le_one (hν : 0 ≤ ν) (s t : ℝ) : weight ν s t ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hν) (abs_nonneg _))

theorem weight_comm (ν s t : ℝ) : weight ν s t = weight ν t s := by
  rw [weight, weight, abs_sub_comm]

theorem weight_triangle (hν : 0 ≤ ν) (s t u : ℝ) :
    weight ν s t * weight ν t u ≤ weight ν s u := by
  rw [weight, weight, weight, ← exp_add, exp_le_exp, ← mul_add]
  exact mul_le_mul_of_nonpos_left (abs_sub_le _ _ _) (neg_nonpos.mpr hν)

theorem mass_pos (hν : 0 < ν) : 0 < mass ν :=
  mul_pos two_pos (inv_pos.mpr (sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hν))))

private theorem sum_side (hν : 0 < ν) (J : Finset ℕ) (n : ℕ) (d : ℕ → ℕ)
    (hi : Set.InjOn d J) (hd : ∀ j ∈ J, |(j : ℝ) - n| = (d j : ℝ)) :
    ∑ j ∈ J, weight ν j n ≤ (1 - exp (-ν))⁻¹ := by
  have hp := (exp_pos (-ν)).le
  have hl := exp_lt_one_iff.mpr (neg_lt_zero.mpr hν)
  rw [← tsum_geometric_of_lt_one hp hl]
  refine le_trans ?_ ((summable_geometric_of_lt_one hp hl).sum_le_tsum
    (J.image d) (fun _ _ => pow_nonneg hp _))
  rw [sum_image hi]
  exact le_of_eq (sum_congr rfl fun j hj => by
    rw [weight, hd j hj, mul_comm, exp_natCast_mul])

theorem sum_weight (hν : 0 < ν) (J : Finset ℕ) (n : ℕ) :
    ∑ j ∈ J, weight ν j n ≤ mass ν := by
  rw [← sum_filter_add_sum_filter_not J (fun j => j ≤ n), mass, two_mul]
  apply add_le_add
  · apply sum_side hν _ _ (fun j => n - j)
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      dsimp at he
      omega
    · intro j hj
      have hj' := (mem_filter.mp hj).2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj')),
        Nat.cast_sub hj']
  · apply sum_side hν _ _ (fun j => j - n)
    · intro i hi j hj he
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      dsimp at he
      omega
    · intro j hj
      have hj' := (not_le.mp (mem_filter.mp hj).2).le
      rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hj')), Nat.cast_sub hj']

/-- The loss in the geometric sum cancels the number of sites over
which a peak can be distributed. -/
theorem mass_le (hν : 0 < ν) {N : ℕ} (hN : 1 ≤ (N : ℝ)) (h : 1 ≤ ν * N) :
    mass ν ≤ 4 * N := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hν))
  have hm : (1 - exp (-ν))⁻¹ ≤ (N : ℝ) + 1 := by
    rw [inv_le_iff_one_le_mul₀ hp, exp_neg, mul_sub, mul_one, ← div_eq_mul_inv]
    have hdiv : ((N : ℝ) + 1) / exp ν ≤ N := by
      rw [div_le_iff₀ (exp_pos _)]
      linarith only [h, mul_le_mul_of_nonneg_left (add_one_le_exp ν) (Nat.cast_nonneg (α := ℝ) N)]
    linarith only [hdiv]
  unfold mass
  linarith only [hm, hN]

/-- Summing shifted geometric tails against a nonnegative summable
sequence preserves summability, with no cutoff at the left endpoint. -/
theorem summable_weighted (hν : 0 < ν) {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n) (hs : Summable f) :
    (∀ j : ℕ, Summable (fun n : ℕ => weight ν j n * f n)) ∧
    Summable (fun j : ℕ => ∑' n : ℕ, weight ν j n * f n) := by
  let g : ℕ × ℕ → ℝ := fun p => weight ν p.2 p.1 * f p.1
  have hg : 0 ≤ g := fun _ => mul_nonneg (weight_pos _ _ _).le (hf _)
  have hw (n : ℕ) : Summable (fun j : ℕ => weight ν j n) :=
    summable_of_sum_le (fun _ => (weight_pos _ _ _).le) (fun J => sum_weight hν J n)
  have hs' : Summable g := by
    refine (summable_prod_of_nonneg hg).mpr ⟨fun n => (hw n).mul_right (f n), ?_⟩
    refine (hs.mul_left (mass ν)).of_nonneg_of_le (fun n => tsum_nonneg
      (fun j => hg (n, j))) (fun n => ?_)
    change (∑' j : ℕ, weight ν j n * f n) ≤ mass ν * f n
    rw [(hw n).tsum_mul_right]
    exact mul_le_mul_of_nonneg_right ((hw n).tsum_le_of_sum_le (fun J => sum_weight hν J n)) (hf n)
  exact (summable_prod_of_nonneg (f := fun p : ℕ × ℕ => g p.swap)
    (fun p => hg p.swap)).mp hs'.prod_symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak
