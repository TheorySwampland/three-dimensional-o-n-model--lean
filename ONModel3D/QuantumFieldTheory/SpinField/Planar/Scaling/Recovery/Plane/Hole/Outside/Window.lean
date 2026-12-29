module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Hole.Distant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Stage

/-! Removing the distant digits leaves a predictor on the exterior
part of the fixed window. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Outside

open Finset MeasureTheory Scaling.Equator.Plane UniqueCFT.Entropy
open Scaling.Equator.Loop.Time.Light.Wave
open Scaling.Equator.Prior.Square (shannon)

variable {Y M L : Finset Sweep.Site} {k : ℕ}

/-- A conditional information budget bounds the loss from dropping the
part of the predictor beyond the fixed window. -/
theorem window (μ : ProbabilityMeasure (Bit → Bool)) (hY : Y ⊆ M) (hM : M ⊆ L)
    (f : UniqueCFT.Entropy.Pattern (block k M) → ℝ) (hf : ∀ p, |f p| ≤ 1)
    (g : UniqueCFT.Entropy.Pattern (block k L \ block k Y) → ℝ) (hg : ∀ p, |g p| ≤ 1) {δ : ℝ}
    (hδ : (∑ p : UniqueCFT.Entropy.Pattern (block k L), UniqueCFT.Entropy.weight μ p *
      (f (restrictBits (block_mono le_rfl hM) p) - g (rest (block k Y) p)) ^ 2) ≤ δ) :
    ∃ g₀ : UniqueCFT.Entropy.Pattern (block k (M \ Y)) → ℝ, (∀ p, |g₀ p| ≤ 1) ∧
      (∑ p : UniqueCFT.Entropy.Pattern (block k M), UniqueCFT.Entropy.weight μ p *
        (f p - g₀ (restrictBits (block_mono le_rfl sdiff_subset) p)) ^ 2) ≤
        δ + 16 * Real.sqrt (cmi (shannon μ) (block k Y)
          (block k (M \ Y)) (block k (L \ M))) := by
  let S := block k (M \ Y)
  let H := block k Y
  let R := block k (L \ M)
  let D := block k L
  have hSM : S ⊆ block k M := block_mono le_rfl sdiff_subset
  have hSD : S ⊆ D := hSM.trans (block_mono le_rfl hM)
  have hHD : H ⊆ D := block_mono le_rfl (hY.trans hM)
  have hRD : R ⊆ D := block_mono le_rfl sdiff_subset
  have hSH : Disjoint S H := block_disjoint _ disjoint_sdiff_self_left
  have hSR : Disjoint S R := block_disjoint _ (disjoint_left.mpr fun _ hs hr =>
    (mem_sdiff.mp hr).2 (sdiff_subset hs))
  have hHR : Disjoint H R := block_disjoint _ (disjoint_left.mpr fun _ hh hr =>
    (mem_sdiff.mp hr).2 (hY hh))
  have hSHM : S ∪ H = block k M := by
    dsimp [S, H]
    rw [← block_union, sdiff_union_of_subset hY]
  have hD : S ∪ H ∪ R = D := by
    rw [hSHM]
    dsimp [R, D]
    rw [← block_union, union_sdiff_of_subset hM]
  have hfg : block k M ⊆ S ∪ H := hSHM.ge
  have hgg : D \ H ⊆ S ∪ R := by
    intro x hx
    obtain ⟨hxD,hxH⟩ := mem_sdiff.mp hx
    rw [← hD] at hxD
    exact (mem_union.mp hxD).elim
      (fun h => (mem_union.mp h).elim (mem_union_left _) (fun h => (hxH h).elim))
      (mem_union_right _)
  let f' : UniqueCFT.Entropy.Pattern (S ∪ H) → ℝ := fun p => f (restrictBits hfg p)
  let g' : UniqueCFT.Entropy.Pattern (S ∪ R) → ℝ := fun p => g (restrictBits hgg p)
  obtain ⟨g₀, hg₀, h₀⟩ := Distant.pattern μ hSH hSR hHR hD hSD hHD hRD
    f' g' (fun p => hf _) (fun p => hg _) (by exact hδ)
  refine ⟨g₀, hg₀, ?_⟩
  let loss : UniqueCFT.Entropy.Pattern (block k M) → ℝ := fun p => (f p - g₀ (restrictBits hSM p)) ^ 2
  rw [← Entropy.sum_weight_mul_restrict μ (block_mono (le_refl k) hM) loss]
  exact h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Hole.Outside
end
