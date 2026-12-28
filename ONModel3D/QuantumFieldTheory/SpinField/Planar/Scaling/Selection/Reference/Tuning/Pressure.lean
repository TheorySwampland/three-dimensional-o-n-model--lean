module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning.Trajectory
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Layer
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! From the finite trajectory to the pressure comparison, restoring
the actual number of cells at each level. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning

open Finset Real

variable {E : ℕ → Type*} [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℝ (E j)]
  {s : ∀ j, State (E j)} {g : ∀ j, E j →L[ℝ] E j} {m : ℕ}
  {r C L M u ρ ε N b A Z W Y : ℝ}

/-- The last level is included in each product. -/
def partition (m : ℕ) (n : ℕ → ℕ) (P : ∀ j, E j → ℝ) (x : ∀ j, E j) : ℝ :=
  ∏ j ∈ range (m+1), exp ((n j : ℝ) * P j (x j))

theorem Trajectory.layers (a : Trajectory s g m r C L M u ρ ε) (h : Bounds r C L M u ρ ε)
    (n : ℕ → ℕ) (P : ∀ j, E j → ℝ) (hb : 0 ≤ b)
    (hn : ∀ j ≤ m, (n j : ℝ) ≤ N * b^(m-j))
    (hp : ∀ j ≤ m, ∃ D, Transfer (s j).B (g j) (.id ℝ ℝ) (P j) D r C L)
    (ha : N * ((L+1)*M + cost C) * ε^2 ≤ A)
    (hz : Z = partition m n P (fun j => (s j).X))
    (hw : W = partition m n P (fun j => (s j).B))
    (hy : Y = partition m n P (fun j => (s j).Y)) :
    Layers m A (b*u^2) ρ Z W Y := by
  refine ⟨fun j => (n j : ℝ) * P j (s j).X, fun j => (n j : ℝ) * P j (s j).B,
    fun j => (n j : ℝ) * P j (s j).Y, hz, hw, hy, ?_⟩
  intro j hj
  obtain ⟨D, hd⟩ := hp j hj
  rw [← mul_sub, ← mul_sub, abs_mul, Nat.abs_cast]
  refine (mul_le_mul (hn j hj) (a.pressure h hj hd) (abs_nonneg _)
    ((Nat.cast_nonneg _).trans (hn j hj))).trans ?_
  have hρ := h.decay
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha
    (show 0 ≤ ρ ^ j * (b * u ^ 2) ^ (m - j) by positivity))
  unfold size
  rw [mul_pow (b : ℝ), mul_pow ε, ← pow_mul, ← pow_mul, Nat.mul_comm 2 (m-j)]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.Tuning
