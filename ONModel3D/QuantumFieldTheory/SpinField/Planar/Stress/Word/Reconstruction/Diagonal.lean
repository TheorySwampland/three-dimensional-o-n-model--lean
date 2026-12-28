module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Reconstruction.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Calibration.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Splitting.Row

/-! Diagonal comparison between a growing tensor slot and its fixed reference version. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Reconstruction

open Critical Scaling NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open scoped Topology

/-- Every fixed small physical width has a prescribed continuum limit. -/
def RowLimit (a : ℕ → Spacing) (f : ℕ → ℕ+ → ℝ) (g : ℝ → ℝ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ R : ℕ → ℕ+, Tendsto R atTop atTop →
    Tendsto (fun k => (a k).val * ((R k).val : ℝ)) atTop (𝓝 t) →
    Tendsto (fun k => f k (R k)) atTop (𝓝 (g t))

/-- For every mesoscopic width, the row values and the target sequence agree
up to an error tending to zero. -/
def Stable (D : Calibration) (a : ℕ → Spacing) (f : ℕ → ℕ+ → ℝ) (u : ℕ → ℝ) : Prop :=
  ∀ R : ℕ → ℕ+, Fits D a (.growing R) →
    Tendsto (fun k => f k (R k) - u k) atTop (𝓝 0)

theorem RowLimit.limit {a : ℕ → Spacing} {D : Calibration}
    {f : ℕ → ℕ+ → ℝ} {g : ℝ → ℝ} {u : ℕ → ℝ} {v : ℝ} (h : RowLimit a f g)
    (ha : Vanishing a) (hs : Stable D a f u) (hg : Tendsto g (𝓝[>] 0) (𝓝 v)) :
    Tendsto u atTop (𝓝 v) := by
  obtain ⟨R, hR, ht⟩ := Recovery.exists_growing D ha hg h
  simpa only [sub_zero, sub_sub_cancel] using! ht.sub (hs R hR)

/-- The leading tensor slot uses width `r` at the current mesh; all remaining
slots keep the prescribed fixed reference readings. -/
def growing (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing)
    (A : Tensor) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    (x : ℕ → Site) (y : ℕ → Fin n → Site) (k : ℕ) (r : ℕ+) : ℝ :=
  word ν Δ B z D (a k) k (growSlot A (fun _ => r) l) (Fin.cons (x k) (y k))

theorem growing_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (Δ B : ℝ)
    (z : Spacing → Spacing) (D : Calibration) (a : ℕ → Spacing)
    (A : Tensor) {n : ℕ} (l : Fin n → Fin 2 ⊕ Tensor)
    (x : ℕ → Site) (y : ℕ → Fin n → Site) (R : ℕ → ℕ+) (k : ℕ) :
    growing ν Δ B z D a A l x y k (R k) =
      word ν Δ B z D (a k) k (growSlot A R l) (Fin.cons (x k) (y k)) := by
  have he := word_reindexSlot (ν := ν) (Δ := Δ) (B := B) (z := z) (D := D)
    (fun _ => k) k (a k) (growSlot A R l)
  rw [growSlot, Fin.comp_cons, Stencil.reindex_reference] at he
  exact congrFun he _

end Reconstruction

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
