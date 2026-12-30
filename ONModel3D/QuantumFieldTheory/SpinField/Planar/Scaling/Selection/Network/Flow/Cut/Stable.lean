module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Reading
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Ring.Units

/-! For a fixed collection of words, record the unshifted pairings and the scalar marked observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology Ring InnerProductSpace

variable {κ ι σ I E P : Type*} [Fintype κ] [Fintype ι] [Fintype σ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- The uniform geometric bound is required for each fixed pair.
The pointwise reading bounds are simultaneous, with no uniformity in the words. -/
structure Stable (l : Filter I) (r : ℝ) (T : ∀ i, H i →L[ℝ] H i) (T₀ : E →L[ℝ] E)
    (u : ∀ i, P → H i) (u₀ : P → E) (c d : κ → P) : Prop where
  pair : ∀ x y, Tendsto (fun i => ⟪u i x,u i y⟫_ℝ) l (𝓝 ⟪u₀ x,u₀ y⟫_ℝ)
  unit : IsUnit (gram u₀ c d)
  marked : ∀ x y, Varies l r (fun i n => ⟪u i x,(scene (T i) (u i) c d).chain n (u i y)⟫_ℝ)
    (fun n => ⟪u₀ x,(scene T₀ u₀ c d).chain n (u₀ y)⟫_ℝ)
  nearby : ∀ᶠ i in l, Symmetric (T i) ∧ Covers (T i) (u i) ∧ Reads (T i) (u i) c d r

namespace Stable

variable {l : Filter I} {r : ℝ} {T : ∀ i, H i →L[ℝ] H i} {T₀ : E →L[ℝ] E}
    {u : ∀ i, P → H i} {u₀ : P → E} {c d : κ → P}

theorem pair_tendsto (h : Stable l r T T₀ u u₀ c d) (x : ι → P) (y : σ → P) :
    Tendsto (fun i => (probe (u i ∘ x)).comp (synth (u i ∘ y))) l
      (𝓝 ((probe (u₀ ∘ x)).comp (synth (u₀ ∘ y)))) := by
  apply tendsto_matrix
  intro a b
  simp only [pair_entry]
  exact h.pair (x a) (y b)

theorem inverse_tendsto (h : Stable l r T T₀ u u₀ c d) :
    Tendsto (fun i => (gram (u i) c d)⁻¹ʳ) l (𝓝 (gram u₀ c d)⁻¹ʳ) := by
  obtain ⟨a,ha⟩ := h.unit
  have hc : ContinuousAt Ring.inverse (gram u₀ c d) := ha ▸ NormedRing.inverse_continuousAt a
  exact hc.tendsto.comp (h.pair_tendsto d c)

theorem varies (h : Stable l r T T₀ u u₀ c d) (x : ι → P) (y : σ → P) :
    Varies l r (fun i n => ((probe (u i ∘ x)).comp
      ((scene (T i) (u i) c d).chain n)).comp (synth (u i ∘ y)))
      (fun n => ((probe (u₀ ∘ x)).comp
        ((scene T₀ u₀ c d).chain n)).comp (synth (u₀ ∘ y))) := by
  apply Varies.matrix
  intro a b
  simp only [step_entry]
  exact h.marked (x a) (y b)

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
