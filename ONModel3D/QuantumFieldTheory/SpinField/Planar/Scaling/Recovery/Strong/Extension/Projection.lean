module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Comparison

/-! Convergence after applying the same affine transformation on both sides of a coupling. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension

open MeasureTheory Filter
open scoped Topology

variable {Ξ Ω Λ : Type*} [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω] [mΛ : MeasurableSpace Λ]
  {ρ : Measure Ξ} {ν : Measure Ω} {μ : Measure Λ} [IsFiniteMeasure ν] [IsFiniteMeasure μ]
  {s : Ξ → Ω} {t : Ξ → Λ} {X Y : Λ → ℝ} {Z V : Ω → ℝ}

theorem affine_projection {p : ℕ → Ξ → Ω} {W : ℕ → Ω → ℝ}
    (hs : ∀ n, MeasurePreserving (p n) ρ ν) (ht : MeasurePreserving t ρ μ)
    {m : ℕ → MeasurableSpace Ω} {M : MeasurableSpace Λ}
    (hm : ∀ n, m n ≤ mΩ) (hM : M ≤ mΛ)
    (hW : ∀ n, MemLp (W n) 2 ν) (hY : MemLp Y 2 μ) (c : ℝ)
    (h : Tendsto (fun n => ∫ ξ, ((ν[W n | m n]) (p n ξ) - (μ[Y | M]) (t ξ)) ^ 2 ∂ρ)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, ((ν[affine c (W n) | m n]) (p n ξ) -
      (μ[affine c Y | M]) (t ξ)) ^ 2 ∂ρ) atTop (𝓝 0) := by
  let _ : MeasurableSpace Λ := mΛ
  refine (affine_limit c (f := fun n => (ν[W n | m n]) ∘ p n)
    (g := (μ[Y | M]) ∘ t) h).congr fun n => ?_
  refine integral_congr_ae ?_
  filter_upwards [pull_affine c (hs n) (hm n) (hW n), pull_affine c ht hM hY]
    with ξ h₁ h₂
  exact congrArg₂ (fun x y : ℝ => (x - y) ^ 2) h₁.symm h₂.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension
end
