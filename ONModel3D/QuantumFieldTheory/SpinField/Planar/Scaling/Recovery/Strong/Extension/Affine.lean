module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction
import Mathlib.Tactic.Ring

/-! Affine recentering of a unit cylinder on the original space and after conditional expectation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension

open MeasureTheory Filter
open scoped Topology

variable {Ξ Ω : Type*} [MeasurableSpace Ξ] [mΩ : MeasurableSpace Ω]
  {ρ : Measure Ξ} {μ : Measure Ω} {s : Ξ → Ω} {X Y : Ω → ℝ}

def affine (c : ℝ) (Y : Ω → ℝ) (ω : Ω) := c * (2 * Y ω - 1)

theorem error_eq (c : ℝ) (f g : Ξ → ℝ) (ρ : Measure Ξ) :
    (∫ ξ, (affine c f ξ - affine c g ξ) ^ 2 ∂ρ) =
      (2 * c) ^ 2 * ∫ ξ, (f ξ - g ξ) ^ 2 ∂ρ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
  unfold affine
  ring

theorem affine_limit (c : ℝ) {f : ℕ → Ξ → ℝ} {g : Ξ → ℝ}
    (h : Tendsto (fun n => ∫ ξ, (f n ξ - g ξ) ^ 2 ∂ρ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ξ, (affine c (f n) ξ - affine c g ξ) ^ 2 ∂ρ) atTop (𝓝 0) := by
  simp only [error_eq]
  simpa only [mul_zero] using h.const_mul ((2 * c) ^ 2)

variable [IsFiniteMeasure μ]

theorem affine_memLp (c : ℝ) (hY : MemLp Y 2 μ) : MemLp (affine c Y) 2 μ :=
  ((hY.const_mul 2).sub (memLp_const (1 : ℝ))).const_mul c

theorem affine_conditional (c : ℝ) {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    (hY : MemLp Y 2 μ) :
    μ[affine c Y | m] =ᵐ[μ] affine c (μ[Y | m]) := by
  let _ : MeasurableSpace Ω := mΩ
  let f := (2 : ℝ) • Y
  let g := fun _ : Ω => (1 : ℝ)
  have hf : Integrable f μ := (hY.const_smul (2 : ℝ)).integrable one_le_two
  have hg : Integrable g μ := integrable_const _
  have h₁ := condExp_smul (μ := μ) c (f - g) m
  have h₂ := condExp_sub hf hg m
  have h₃ : μ[f | m] =ᵐ[μ] (2 : ℝ) • μ[Y | m] := condExp_smul _ _ _
  have h₄ : μ[g | m] = g := condExp_const hm _
  change μ[c • (f - g) | m] =ᵐ[μ] _
  filter_upwards [h₁, h₂, h₃] with ω h₁' h₂' h₃'
  rw [h₁', Pi.smul_apply, h₂', Pi.sub_apply, h₃', h₄]
  rfl

theorem pull_affine (c : ℝ) (hs : MeasurePreserving s ρ μ)
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) (hY : MemLp Y 2 μ) :
    (μ[affine c Y | m]) ∘ s =ᵐ[ρ] affine c ((μ[Y | m]) ∘ s) := by
  let _ : MeasurableSpace Ω := mΩ
  exact hs.quasiMeasurePreserving.ae (affine_conditional c hm hY)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Strong.Extension
end
