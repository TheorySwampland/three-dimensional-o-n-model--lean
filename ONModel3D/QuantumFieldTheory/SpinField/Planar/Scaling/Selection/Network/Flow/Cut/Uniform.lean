module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Quantitative
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Test

/-! Choose the approximation tolerance before replacing any polynomial test by a bounded one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Filter
open scoped Topology Ring InnerProductSpace

variable {κ ι σ I E P : Type*} [Fintype κ] [Fintype ι] [Fintype σ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

namespace Stable

variable {l : Filter I} {r : ℝ} {T : ∀ i, H i →L[ℝ] H i} {T₀ : E →L[ℝ] E}
    {u : ∀ i, P → H i} {u₀ : P → E} {c d : κ → P}

variable [l.NeBot] [∀ i, CompleteSpace (H i)] {τ : Type*} [Fintype τ]
    {q₀ q θ θe : ℝ} {v : ∀ i, H i} {W : ∀ i, Submodule ℝ (H i)}
    {x : ι → P} {w : ι → ℝ} {y : σ → P} {s : σ → ℝ} {z : τ → P} {t : τ → ℝ}

theorem estimates (h : Stable l r T T₀ u u₀ c d)
    (hr : 0 < r) (hq : r < q₀) (h₀ : q₀ < q) (hq' : q < 1)
    (hθ : r < θ) (he : r < θe)
    (ht₀ : ‖T₀-expansion (u₀ ∘ x) w‖ < q₀)
    (hv₀ : ‖T₀-expansion (u₀ ∘ y) s‖ < θ)
    (hp₀ : ‖T₀-expansion (u₀ ∘ z) t‖ < θe)
    (hx : ∀ᶠ i in l, T i (v i) = v i)
    (hi : ∀ᶠ i in l, ∀ a ∈ W i, T i a ∈ W i)
    (hk : ∀ᶠ i in l, Kills (expansion (u i ∘ y) s) (v i) ⊤)
    (hk' : ∀ᶠ i in l, Kills (expansion (u i ∘ z) t) (v i) (W i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ L : ℝ, 0 ≤ L → ∀ f : ∀ i, ι → H i,
      (∀ᶠ i in l, ∀ j, ‖u i (x j)-f i j‖ ≤ ε) →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ i in l, Estimate (T i) (v i) (W i) (f i) q θ θe L C := by
  obtain ⟨M,hM,hm⟩ := weighted_uniform (p := fun i => u i ∘ x) (z := u₀ ∘ x)
    (fun j => h.pair (x j) (x j)) w
  obtain ⟨ε,hε,htol⟩ := tolerance h₀ hM
  refine ⟨ε,hε,fun _ hL f hf => ?_⟩
  exact Mark.quantitative (g := fun i => u i ∘ x) (f := f) (v := v) (P := W)
    hr hq hq' hθ he (h.comparison x w) (h.comparison y s) (h.comparison z t)
    ht₀ hv₀ hp₀ (h.nearby.mono fun _ hi => hi.1) hx hi hk hk' hM hm hL hε.le hf htol

end Stable

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
