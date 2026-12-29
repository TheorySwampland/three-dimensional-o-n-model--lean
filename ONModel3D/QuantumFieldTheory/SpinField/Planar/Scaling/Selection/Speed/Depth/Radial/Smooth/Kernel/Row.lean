module

public import Mathlib.Data.Nat.Dist
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.PSeries
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! One kernel row has uniformly bounded mass after paying for the
square of its width. The comparison is made on integer displacements. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth

def entry (g q : ℕ → ℝ) (j n : ℕ) : ℝ :=
  g j / (1 + q j * (Nat.dist n j : ℝ)) ^ 2

theorem entry_nonneg {g q : ℕ → ℝ} {j n : ℕ} (hg : 0 ≤ g j) : 0 ≤ entry g q j n :=
  div_nonneg hg (sq_nonneg _)

private def base (z : ℤ) : ℝ := 1 / (1 + (z.natAbs : ℝ)) ^ 2

private theorem base_summable : Summable base := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_pow.mpr (show 1 < (2 : ℕ) by decide))
  apply Summable.of_nat_of_neg
  · simpa [base, Nat.cast_add, add_comm] using h
  · simpa [base, Nat.cast_add, add_comm] using h

private theorem natAbs_shift (n j : ℕ) :
    ((n : ℤ) - (j : ℤ)).natAbs = Nat.dist n j := by
  rcases le_total n j with h | h
  · rw [Int.natAbs_natCast_sub_natCast_of_le h, Nat.dist_eq_sub_of_le h]
  · rw [Int.natAbs_natCast_sub_natCast_of_ge h, Nat.dist_eq_sub_of_le_right h]

theorem row_mass {g q : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (hq : ∀ j, 0 < q j)
    (h₁ : ∀ j, q j ≤ 1) :
    ∃ C : ℝ, ∀ j, Summable (entry g q j) ∧ (∑' n, entry g q j n) ≤ C * (g j / q j ^ 2) := by
  refine ⟨∑' z, base z, ?_⟩
  intro j
  let p (n : ℕ) := (g j / q j ^ 2) * base ((n : ℤ) - (j : ℤ))
  have hinj : Function.Injective (fun n : ℕ => (n : ℤ) - (j : ℤ)) := by
    intro n m h
    change (n : ℤ) - (j : ℤ) = (m : ℤ) - (j : ℤ) at h
    omega
  have hp : Summable p := (base_summable.comp_injective hinj).mul_left _
  have hqj := hq j
  have hle (n : ℕ) : entry g q j n ≤ p n := by
    have hd : q j * (1 + (Nat.dist n j : ℝ)) ≤ 1 + q j * (Nat.dist n j : ℝ) := by
      rw [mul_add, mul_one]
      exact add_le_add (h₁ j) le_rfl
    calc
      _ ≤ g j / (q j * (1 + (Nat.dist n j : ℝ))) ^ 2 :=
        div_le_div_of_nonneg_left (hg j) (by positivity) (pow_le_pow_left₀ (by positivity) hd 2)
      _ = _ := by simp only [p, base, natAbs_shift, mul_pow, mul_one_div, div_div]
  have hs := hp.of_nonneg_of_le (fun _ => entry_nonneg (hg j)) hle
  refine ⟨hs, (hs.tsum_le_tsum hle hp).trans ?_⟩
  calc
    (∑' n, p n) = (g j / q j ^ 2) * (∑' n : ℕ, base ((n : ℤ) - (j : ℤ))) := tsum_mul_left
    _ ≤ (g j / q j ^ 2) * (∑' z, base z) := mul_le_mul_of_nonneg_left
      (tsum_comp_le_tsum_of_inj base_summable (fun _ => div_nonneg zero_le_one (sq_nonneg _)) hinj)
      (div_nonneg (hg j) (sq_nonneg _))
    _ = _ := mul_comm _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth
end
