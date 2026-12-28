module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Variance.Tile
public import MaximalCorrelation.Dimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Axial and face-diagonal pairs of odd mirrors

For two coordinate normals use the coarse coordinate lattice. For two
diagonal normals the same cubic lattice lies in the span of the two
diagonal steps of half the length and the remaining coordinate step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial

open MeasureTheory ProbabilityTheory Finset
open QFTInfra.LatticeMaximalCorrelation

variable {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)} [IsFiniteMeasure μ]
    {F G : Configuration S → ℝ} {N p : ℕ} {n : Normal}

open Normal (axis diag)
variable {r : ℕ} {i j k : Fin 3}

theorem third (hij : i ≠ j) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧ ∀ l, l = i ∨ l = j ∨ l = k :=
  (show ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k ∧
    ∀ l, l = i ∨ l = j ∨ l = k by decide) i j hij

theorem covers_axis (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ l, l = i ∨ l = j ∨ l = k) (L : ℕ) :
    Covers L (L • (axis i).v) (L • (axis j).v) (L • (axis k).v) := by
  intro x
  refine ⟨x i, x j, x k, ?_⟩
  funext l
  rcases h l with hl | hl | hl <;> subst l <;>
    simp [hij, hik, hjk, hij.symm, hik.symm, hjk.symm] <;> ring

theorem covers_diag (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ∀ l, l = i ∨ l = j ∨ l = k) (p : ℕ) :
    Covers (2*p) (p • (diag i j hij 1 (.inl rfl)).v)
      (p • (diag i j hij (-1) (.inr rfl)).v) ((2*p) • (axis k).v) := by
  intro x
  refine ⟨x i + x j, x i - x j, x k, ?_⟩
  funext l
  rcases h l with hl | hl | hl <;> subst l <;>
    simp [hij, hik, hjk, hij.symm, hik.symm, hjk.symm] <;> ring

theorem axis_grid (hμ : IsReflectionPositiveState μ)
    (hf : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (axis i).reflect 0 F = -F) (hj : (axis j).reflect 0 F = -F) :
    UniformGrid μ ((2*(2*r)) • (axis i).v) ((2*(2*r)) • (axis j).v)
      ((2*(2*r)) • (axis k).v) F := by
  have hx : OddLayer μ (axis i) (2*(2*r)) F := ⟨hf.slab _ (by omega), hi⟩
  have hy : OddLayer μ (axis j) (2*(2*r)) F := ⟨hf.slab _ (by omega), hj⟩
  have ha : (axis i).ht ((2*(2*r)) • (axis k).v) = 0 := by
    rw [map_nsmul]; simp [hik]
  refine grid_variance hμ hx hy (by simp [hij]) ha ?_ ?_
  · rw [map_nsmul]; simp [hjk]
  · exact line_from_split hμ hx ha
      (hf.slab (diag i k hik 1 (.inl rfl)) le_rfl)
      (hf.slab (diag i k hik (-1) (.inr rfl)) le_rfl)
      (diagonal_step_height hik _ rfl) (diagonal_step_height hik _ rfl)
      (diagonal_split_axis hik rfl)

theorem diag_grid (hμ : IsReflectionPositiveState μ)
    (hf : IsLocalL2 μ (Metric.closedBall 0 r) F)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hi : (diag i j hij 1 (.inl rfl)).reflect 0 F = -F)
    (hj : (diag i j hij (-1) (.inr rfl)).reflect 0 F = -F) :
    UniformGrid μ ((2*r) • (diag i j hij 1 (.inl rfl)).v)
      ((2*r) • (diag i j hij (-1) (.inr rfl)).v) ((2*(2*r)) • (axis k).v) F := by
  have hx : OddLayer μ (diag i j hij 1 (.inl rfl)) (2*r) F := ⟨hf.slab _ le_rfl, hi⟩
  have hy : OddLayer μ (diag i j hij (-1) (.inr rfl)) (2*r) F := ⟨hf.slab _ le_rfl, hj⟩
  have ha : (diag i j hij 1 (.inl rfl)).ht ((2*(2*r)) • (axis k).v) = 0 := by
    rw [map_nsmul]; simp [hik, hjk]
  refine grid_variance hμ hx hy (by simp [hij, hij.symm]) ha ?_ ?_
  · rw [map_nsmul]; simp [hik, hjk]
  · exact line_from_split hμ hx ha
      (hf.slab (diag i k hik 1 (.inl rfl)) le_rfl)
      (hf.slab (diag j k hjk (-1) (.inr rfl)) le_rfl)
      (diagonal_step_height hik _ rfl) (diagonal_step_height hjk _ rfl)
      (diagonal_split_plus hij hik hjk _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Spatial
end
