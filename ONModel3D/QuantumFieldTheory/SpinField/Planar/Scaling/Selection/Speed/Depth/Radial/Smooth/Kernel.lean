module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth.Kernel.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth.Kernel.Width
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Summable nonnegative data have a summable majorant that is slowly
varying over every fixed block and has global quadratic comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth

open Filter
open scoped Topology

private theorem entry_compare {g q : ℕ → ℝ} {j n i : ℕ} {a : ℝ}
    (hg : 0 ≤ g j) (hq : 0 ≤ q j)
    (h : 1 + q j * (Nat.dist i j : ℝ) ≤ a * (1 + q j * (Nat.dist n j : ℝ))) :
    entry g q j n ≤ a ^ 2 * entry g q j i := by
  rw [entry, entry, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ ≤ g j * (a * (1 + q j * (Nat.dist n j : ℝ))) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 2) hg
    _ = _ := by ring

private theorem distance (n i j : ℕ) :
    (Nat.dist i j : ℝ) ≤ (Nat.dist n i : ℝ) + (Nat.dist n j : ℝ) := by
  exact_mod_cast ((Nat.dist.triangle_inequality i n j).trans_eq
    (congrArg (· + Nat.dist n j) (Nat.dist_comm i n)))

/-- Dominate a summable nonnegative sequence with a summable sequence whose
ratios are uniformly bounded on each fixed late block. -/
theorem kernel {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (hs : Summable g) :
    ∃ f : ℕ → ℝ, (∀ n, g n ≤ f n) ∧ Summable f ∧
      (∀ n i, f n ≤ ((Nat.dist n i : ℝ) + 1) ^ 2 * f i) ∧
      ∀ k : ℕ, ∀ᶠ n in atTop, ∀ i, Nat.dist n i ≤ k → f n ≤ 4 * f i := by
  obtain ⟨q, hq, h₁, hlim, hweight⟩ := exists_rate hg hs
  obtain ⟨C, hC⟩ := row_mass hg hq h₁
  have hprod : Summable (fun p : ℕ × ℕ => entry g q p.1 p.2) :=
    (summable_prod_of_nonneg (fun p => entry_nonneg (hg p.1))).mpr
      ⟨fun j => (hC j).1, (hweight.mul_left C).of_nonneg_of_le
        (fun j => tsum_nonneg fun _ => entry_nonneg (hg j)) (fun j => (hC j).2)⟩
  let f (n : ℕ) := ∑' j, entry g q j n
  have hcol (n : ℕ) : Summable fun j => entry g q j n := hprod.prod_symm.prod_factor n
  have compare {n i : ℕ} {A : ℝ} (h : ∀ j, entry g q j n ≤ A * entry g q j i) :
      f n ≤ A * f i := by
    simpa only [f, tsum_mul_left] using (hcol n).tsum_le_tsum h ((hcol i).mul_left A)
  refine ⟨f, ?_, hprod.prod_symm.prod, ?_, ?_⟩
  · intro n
    simpa only [f, entry, Nat.dist_self, Nat.cast_zero, mul_zero, add_zero, one_pow, div_one]
      using (hcol n).le_tsum n (fun j _ => entry_nonneg (hg j))
  · intro n i
    apply compare
    intro j
    refine entry_compare (hg j) (hq j).le ?_
    have hd := mul_le_mul_of_nonneg_left (distance n i j) (hq j).le
    rw [mul_add] at hd
    have hm := mul_le_mul_of_nonneg_right (h₁ j) (Nat.cast_nonneg (Nat.dist n i) : (0 : ℝ) ≤ _)
    have hd₀ : 0 ≤ (Nat.dist n i : ℝ) * (q j * (Nat.dist n j : ℝ)) :=
      mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hq j).le (Nat.cast_nonneg _))
    nlinarith only [hd, hm, hd₀]
  · intro k
    have hqk : Tendsto (fun j => q j * (k : ℝ)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hlim.mul_const (k : ℝ)
    obtain ⟨J, hJ⟩ := eventually_atTop.mp
      (hqk.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
    filter_upwards [eventually_ge_atTop (J + k)] with n hn
    intro i hi
    apply compare
    intro j
    have hsmall : q j * (Nat.dist n i : ℝ) ≤ 1 + q j * (Nat.dist n j : ℝ) := by
      have hi' : (Nat.dist n i : ℝ) ≤ k := by exact_mod_cast hi
      have hki := mul_le_mul_of_nonneg_left hi' (hq j).le
      by_cases hj : J ≤ j
      · exact (hki.trans (hJ j hj)).trans
          (le_add_of_nonneg_right (mul_nonneg (hq j).le (Nat.cast_nonneg _)))
      · have hk : k ≤ Nat.dist n j := by
          rw [Nat.dist_eq_sub_of_le_right (by omega)]
          omega
        have hk' : (k : ℝ) ≤ Nat.dist n j := by exact_mod_cast hk
        exact (hki.trans (mul_le_mul_of_nonneg_left hk' (hq j).le)).trans
          (le_add_of_nonneg_left zero_le_one)
    have hd := mul_le_mul_of_nonneg_left (distance n i j) (hq j).le
    rw [mul_add] at hd
    have he : 1 + q j * (Nat.dist i j : ℝ) ≤ 2 * (1 + q j * (Nat.dist n j : ℝ)) := by
      linarith only [hd, hsmall]
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num] using entry_compare (hg j) (hq j).le he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Smooth
end
