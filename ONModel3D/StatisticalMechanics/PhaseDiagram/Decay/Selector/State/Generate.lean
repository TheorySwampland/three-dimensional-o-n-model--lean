module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State.Touch
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.Source.Approximation
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Duration.Diagram.Result
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Chain.Low.Result

/-! The circle and magnetic data of the limiting critical state.
The factorial estimate is for a prescribed permutation, before summation over
cyclic orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State

open Finset MeasureTheory Filter
open Fat
open Mark (Converges Masses)
open scoped Classical ENNReal Topology


variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {i j : Fin N}

theorem third (hN : 3 ≤ N.val) (i j : Fin N) : ∃ m : Fin N, m ≠ i ∧ j ≠ m := by
  have h : 1 < (univ.erase i).card := by
    rw [card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]
    omega
  obtain ⟨m, hm, hmj⟩ := exists_mem_ne h j
  exact ⟨m, ne_of_mem_erase hm, hmj.symm⟩

theorem factorial {H : ℕ → ℝ} (hH : ∀ n, 0 < H n) {C : ℝ} (hC : 0 < C)
    (h : ∀ p : ℕ, H (p + 2) ≤ C ^ (p + 1) * p.factorial) : Factorial H := by
  refine ⟨max C 1, le_max_right _ _, fun p => ?_⟩
  rw [abs_of_pos (hH _)]
  exact (h p).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hC.le (le_max_left _ _) _) (by positivity))

/-- All fields of the circle model along each common cluster limit. -/
theorem generated (hN : 3 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hf : Chain.IsFree i j ν) (hc : Chain.Colour i j ν) : Kernel.Generated h i j := by
  obtain ⟨m, hm, hjm⟩ := third hN i j
  obtain ⟨E⟩ := Colour.frame hN
  have hL := Chain.low h hij hm hjm hf
  have hP := Chain.pinch h hij hf
  intro A hA α hα ha D b
  obtain ⟨H, hH, hB, C, hC, hfac⟩ :=
    Duration.cell_factorial h hij hm hjm hf hL hP (hf.positive h hij) D
  have ht := converges h hij hm hjm hf hA D
  let T : Soup α H D b := {
    mass := masses h i j D A
    fair := Source.Fair D b
    pos := hα
    nonneg := fun g _ _ => nonneg h hij hm hjm hf hA D g
    empty := fun g _ _ _ => empty h hij hm hjm hf hA D g
    bound := fun _ _ _ z σ => bound ht hA hB z σ
    crowd := crowd h hij hm hjm hf hA ht
    potential := fun _ hQ => Source.Fair.potential hQ
    positive := fun g _ hQ => Source.Fair.positive E hij hA ht hc ha g hQ
    square := fun _ _ hU _ hε => Source.approximation hU hε
  }
  exact ⟨H, T, factorial hH hC hfac, ht⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Selector.State
end
