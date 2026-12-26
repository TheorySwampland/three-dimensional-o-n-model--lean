module

public import ONModel3D.StatisticalMechanics.Susceptibility.Prism.Bond

/-! The partition function with or without a field is a strictly positive
real transfer cycle at every admissible period, including zero tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Prism

open MeasureTheory
open LeeYang (prior)
open FixedCenter.Large (prismMap twist uniform)
open FixedCenter.Large.Charge (cycle layerKernel plane cycle_pos)
open Stiffness.Slab (act Plate fieldPotential integral_field_prism)

variable {N : ℕ+} {i j : Fin N} {β : ℝ}

theorem field_untwisted (β : ℝ) (i j : Fin N) (h : ℝ) (n L : ℕ) :
    fieldPartition β i j h 0 n L =
      (LeeYang.partition (act i Prod.fst
        (FixedCenter.Large.target (prismMap (n+3) (L+3))) (fun _ => β) (fun _ => h)) : ℂ) := by
  rw [field_twist, LeeYang.partition, ← integral_complex_ofReal]
  simp [twist]

/-- Period n+3 in time corresponds to the cycle index n+1. -/
theorem field_cycle (hβ : 0 ≤ β) (hij : i ≠ j) (h μ : ℝ) (n L : ℕ) :
    fieldPartition β i j h μ n L =
      (cycle (prior (Plate (L+3)) N) (layerKernel β (fun _ => (plane hij).turn) (fun _ => μ)
        (fieldPotential β i h (L+3))) (n+1) : ℂ) := by
  rw [field_twist]
  exact integral_field_prism (M := L+3) (h := h) hβ hij (n+1) μ

theorem partition_cycle (hβ : 0 ≤ β) (hij : i ≠ j) (μ : ℝ) (n L : ℕ) :
    partition β i j μ n L =
      (cycle (prior (Plate (L+3)) N) (layerKernel β (fun _ => (plane hij).turn) (fun _ => μ)
        (fieldPotential β i 0 (L+3))) (n+1) : ℂ) := by
  rw [← field_zero, field_cycle hβ hij]

theorem field_real_pos (hβ : 0 ≤ β) (hij : i ≠ j) (h μ : ℝ) (n L : ℕ) :
    (fieldPartition β i j h μ n L).im = 0 ∧ 0 < (fieldPartition β i j h μ n L).re := by
  rw [field_cycle hβ hij]
  exact ⟨Complex.ofReal_im _, cycle_pos hβ _ _ _ _⟩

theorem real_pos (hβ : 0 ≤ β) (hij : i ≠ j) (μ : ℝ) (n L : ℕ) :
    (partition β i j μ n L).im = 0 ∧ 0 < (partition β i j μ n L).re := by
  rw [← field_zero]
  exact field_real_pos hβ hij _ _ _ _

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Prism
end
