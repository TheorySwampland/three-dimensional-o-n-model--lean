module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Small
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Pole.Normalization

/-! Send the finite free volume to infinity at fixed star strength.
It suffices that the hard-wired response is small along a subsequence
of boxes. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole

open MeasureTheory Filter StatisticalMechanics PhaseDiagram NonGaussian.Bridge
open Ring.Lattice.Certificate (joint mean continuous_weight continuous_phase)
open scoped Topology

variable {β : ℝ} {s : ℕ}

private theorem free_limit (hβ : 0 ≤ β) {F : SpinConfiguration 2 → ℝ} (hc : Continuous F) :
    Tendsto (fun N => ∫ σ, F σ ∂(XY.freeLaw β (box N)).toMeasure)
      atTop (𝓝 (∫ σ, F σ ∂(XY.freeState β).toMeasure)) :=
  ((ProbabilityMeasure.continuous_integral_continuousMap
    (⟨F, hc⟩ : C(SpinConfiguration 2, ℝ))).tendsto _).comp
      (XY.tendsto_freeLaw hβ eventually_subset_box)

theorem normalized_of_small (hβ : 0 ≤ β) (hs : 1 ≤ s)
    (hu : ∃ᶠ N in atTop, twoEnds hβ s N ≤ 1/8) : Normalized β s 2 := by
  intro t ht
  have hA := (continuous_weight (cube s 0) 0 t).comp continuous_phase
  have hB := (continuous_weight (cube s (center s)) (center s) t).comp continuous_phase
  apply le_of_tendsto_of_tendsto_of_frequently (free_limit hβ (hA.fun_mul hB))
    (((free_limit hβ hA).mul (free_limit hβ hB)).const_mul 2)
  refine (hu.and_eventually ((eventually_subset_box (cube s 0)).and
    (eventually_subset_box (cube s (center s))))).mono fun N h => ?_
  obtain ⟨hn,h₁,h₂⟩ := h
  rw [Weak.twoEnds_eq, ← block_zero, ← block_center] at hn
  have hd : Disjoint (block s N 0) (block s N (center s)) := by
    rw [block_zero, block_center]
    exact Weak.disjoint hs N
  change joint (XY.freeLaw β (box N)) (cube s 0) (cube s (center s)) 0 (center s) t ≤
    2 * (mean (XY.freeLaw β (box N)) (cube s 0) 0 t *
      mean (XY.freeLaw β (box N)) (cube s (center s)) (center s) t)
  rw [Ring.Star.finite_joint hβ h₁ h₂ (centre_mem _ _) (centre_mem _ _),
    Ring.Star.finite_mean hβ h₁ (centre_mem _ _), Ring.Star.finite_mean hβ h₂ (centre_mem _ _)]
  let a : ↥(box N) := ⟨0,h₁ (centre_mem _ _)⟩
  let b : ↥(box N) := ⟨center s,h₂ (centre_mem _ _)⟩
  exact Ring.Star.pair_le _ (fun _ => hβ) hd
    (a := a) (b := b) (mem_block.mpr (centre_mem _ _)) (mem_block.mpr (centre_mem _ _))
    t ht (given_le (freeGraph hβ (box N)) hd hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Wire.Pole
