module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Symmetric
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Lattice.Circle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! One refinement of an integer reading. When every charge of the coarse
mesh is the sum of the four charges of the fine mesh, the two readings
differ by the first two charges of the fine mesh alone. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Finset

variable {K κ F : ℕ → ℝ} {J : ℝ} {n m : ℕ}

private theorem prefix_eq (h : ∀ k, 0 < k → k ≤ n → K k = 2 * F (k+1) - F k - F (k+2)) :
    prefixCost K n = F (n+1) - F (n+2) - (F 1 - F 2) := by
  let g (j : ℕ) := F (j+1) - F (j+2)
  have hm : ∀ k ∈ Ioc 0 n, K k = g k - g (k-1) := fun k hk => by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hk
    dsimp only [g]
    rw [h k h₁ h₂, show k-1+1 = k by omega, show k-1+2 = k+1 by omega]
    ring
  rw [prefixCost, sum_congr rfl hm, Loop.Lattice.telescope g 0 n (Nat.zero_le n)]

private theorem reading_eq (hn : 0 < n)
    (h : ∀ k, 0 < k → k + 2 ≤ 12*n → K k = 2 * F (k+1) - F k - F (k+2)) :
    reading J K n = J - 2 * (F (4*n) - F (12*n) - 8 * n * (F 1 - F 2)) := by
  have hm : ∀ l ∈ Ioc (4*n) (12*n), prefixCost K (l-2) = -(F l - F (l-1)) - (F 1 - F 2) :=
    fun l hl => by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hl
    rw [prefix_eq fun k hk hk' => h k hk (by omega), show l-2+1 = l-1 by omega,
      show l-2+2 = l by omega]
    ring
  rw [reading, sum_congr rfl hm, sum_sub_distrib, sum_neg_distrib,
    Loop.Lattice.telescope F _ _ (by omega), sum_const, Nat.card_Ioc, nsmul_eq_mul,
    show 12*n - 4*n = 8*n by omega, Nat.cast_mul, Nat.cast_ofNat]
  ring

private theorem exists_second (κ : ℕ → ℝ) :
    ∃ f : ℕ → ℝ, ∀ j, κ j = 2 * f (j+1) - f j - f (j+2) := by
  refine ⟨fun j => -∑ a ∈ range j, ∑ i ∈ range a, κ i,fun j => ?_⟩
  dsimp only
  rw [sum_range_succ _ (j+1), sum_range_succ _ j, sum_range_succ κ j]
  ring

/-- The pole and all charges with a long base cancel in one refinement. -/
theorem reading_step (J : ℝ) (hm : 0 < m)
    (h : ∀ k, 0 < k → k + 2 ≤ 12*m → K k = κ (2*k) + 2 * κ (2*k+1) + κ (2*k+2)) :
    reading J K m - reading J κ (2*m) = 16 * m * (2 * κ 1 + κ 2) := by
  obtain ⟨f,hf⟩ := exists_second κ
  have h₁ : ∀ k, 0 < k → k + 2 ≤ 12*m →
      K k = 2 * f (2*(k+1)) - f (2*k) - f (2*(k+2)) := fun k hk hk' => by
    rw [h k hk hk', hf (2*k), hf (2*k+1), hf (2*k+2)]
    ring_nf
  rw [reading_eq (F := fun j => f (2*j)) hm h₁,
    reading_eq (F := f) (by omega) fun k _ _ => hf k, hf 1, hf 2, Nat.cast_mul, Nat.cast_ofNat,
    show 2*(4*m) = 4*(2*m) by ring, show 2*(12*m) = 12*(2*m) by ring]
  norm_num only
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
