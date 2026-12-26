module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Linear
import Mathlib.Tactic.Linarith

/-! Splitting the grid layers at the distance between two marks. We use every second
dyadic layer, with spatial mesh `4⁻ᵏ` and amplitude `2⁻ᵏ`, as in (5). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram

open Finset

variable {d L : ℝ}

theorem frequency (hL : 1 ≤ L) (hd : 0 < d) (hd' : d ≤ L) :
    ∃ k : ℕ, 2 ≤ 2 ^ k * √d ∧ 2 ^ k * √d ≤ 4 * L := by
  have hs : 0 < √d := Real.sqrt_pos.mpr hd
  obtain ⟨k, h1, h2⟩ := exists_nat_pow_near (le_max_left 1 (2 / √d)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨k + 1, (div_le_iff₀ hs).mp ((le_max_right _ _).trans h2.le), ?_⟩
  have h3 : (2 : ℝ) ^ k * √d ≤ 2 * L := by
    rcases le_max_iff.mp h1 with h | h
    · refine (mul_le_mul_of_nonneg_right h hs.le).trans ?_
      rw [one_mul, Real.sqrt_le_iff]
      exact ⟨by linarith, by nlinarith⟩
    · exact ((le_div_iff₀ hs).mp h).trans (by linarith)
  rw [pow_succ]
  linarith

/-- The minimum of the Lipschitz and amplitude bounds at level `k`. -/
def modulus (d : ℝ) (k : ℕ) := min (2 ^ k * d) ((2 : ℝ) ^ k)⁻¹

theorem modulus_nonneg (hd : 0 ≤ d) (k : ℕ) : 0 ≤ modulus d k :=
  le_min (by positivity) (by positivity)

theorem modulus_head (hd : 0 ≤ d) {k : ℕ} (hk : 2 ^ k * √d ≤ 4 * L) :
    ∑ j ∈ range k, modulus d j ≤ 4 * L * √d := by
  refine le_trans (b := ∑ j ∈ range k, 2 ^ j * d)
    (sum_le_sum fun _ _ => min_le_left _ _) ?_
  rw [← sum_mul]
  have h1 : ∑ j ∈ range k, (2 : ℝ) ^ j ≤ 2 ^ k := by linarith [geom_sum_mul (2 : ℝ) k]
  refine (mul_le_mul_of_nonneg_right h1 hd).trans ?_
  have h2 := mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg d)
  rwa [mul_assoc, Real.mul_self_sqrt hd] at h2

theorem modulus_tail (r : ℕ) {k : ℕ} (hk : 2 ≤ 2 ^ k * √d) :
    ∑ j ∈ range r, modulus d (k + j) ≤ 2 * √d := by
  refine le_trans (b := ∑ j ∈ range r, ((2 : ℝ) ^ (k + j))⁻¹)
    (sum_le_sum fun _ _ => min_le_right _ _) ?_
  simp only [pow_add, mul_inv, ← inv_pow, ← mul_sum]
  have h1 : ∑ j ∈ range r, ((2 : ℝ)⁻¹) ^ j ≤ 2 := by
    linarith [geom_sum_mul ((2 : ℝ)⁻¹) r, pow_nonneg (by positivity : 0 ≤ (2 : ℝ)⁻¹) r]
  have h2 : ((2 : ℝ)⁻¹) ^ k ≤ √d := by
    rw [inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  exact (mul_le_mul h2 h1 (sum_nonneg fun _ _ => by positivity)
    (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _)

theorem modulus_sum (hL : 1 ≤ L) (hd : 0 < d) (hd' : d ≤ L) (J : Finset ℕ) :
    ∑ k ∈ J, modulus d k ≤ (4 * L + 2) * √d := by
  obtain ⟨k, h1, h2⟩ := frequency hL hd hd'
  let r := J.sup id + 1
  have hs : J ⊆ range (k + r) := fun j hj => mem_range.mpr
    (lt_of_lt_of_le (Nat.lt_succ_of_le (le_sup (f := id) hj)) (Nat.le_add_left _ _))
  refine (sum_le_sum_of_subset_of_nonneg hs fun j _ _ => modulus_nonneg hd.le j).trans ?_
  rw [sum_range_add, add_mul]
  exact add_le_add (modulus_head hd.le h2) (modulus_tail r h1)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram
end
