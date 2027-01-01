module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap.Crop.Flat

/-! Finite sums and eventual equality preserve all-order estimates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap

open Filter Reference Residual
open Meet (PositiveScale)
open Reverse (Row lift normAt normAt_nonneg normAt_mono)
open Actual.Update.Dual (Priced)
open scoped Classical

local notation "Time" => ℕ × ℤ

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {y : ℕ → ℝ} {q : Time → Letters A}
    {S : ℕ → ℕ} {F G : ∀ s : Time, Reverse.Row A (S s.1)}

theorem Flat.congr (hf : Flat l y q S F)
    (he : ∀ B > (0:ℝ), ∀ᶠ i in slice l y B, F i = G i) : Flat l y q S G := by
  obtain ⟨k,hk,hf⟩ := hf
  refine ⟨k,hk,fun B hB j => ?_⟩
  obtain ⟨a,hf⟩ := hf B hB j
  exact ⟨a,(hf.and (he B hB)).mono fun i hi => hi.2 ▸ hi.1⟩

theorem Flat.sum {W : ℕ → ∀ s : Time, Reverse.Row A (S s.1)}
    (h : ∀ d, Flat l y q S (W d)) (hy : PositiveScale l y) (N : ℕ) :
    Flat l y q S (fun i => ∑ d ∈ Finset.range N, W d i) := by
  induction N with
  | zero => simpa only [Finset.range_zero,Finset.sum_empty] using
      (Flat.zero (q := q) (S := S) hy)
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact ih.add (h N) hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Overlap
end
