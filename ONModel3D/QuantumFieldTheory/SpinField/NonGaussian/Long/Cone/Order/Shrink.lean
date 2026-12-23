module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order.Local

/-! All inputs pass to a smaller ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order

open MeasureTheory Filter
open Bridge Bridge.Chain
open Height.Wave (Space)
open State (Window)
open scoped ENNReal Topology

variable {ι : Type*} {𝒰 : Filter ι} {M : ι → Medium} {G κ φ : Space → ℝ}
  {α ρ₀ ρ₁ ρ C₀ : ℝ} {l : List (Space → ℝ)} {σ τ : ∀ i, (M i).I → ℝ≥0∞}

theorem Windows.mono (h : Windows l ρ₁) (hρ : ρ₁ ≤ ρ) : Windows l ρ :=
  fun φ hφ => Window.mono (h φ hφ) hρ

theorem Base.mono (h : Base κ ρ₁) (hρ : ρ₁ ≤ ρ) : Base κ ρ := ⟨Window.mono h.window hρ,h.mass⟩

theorem Medium.within_mono (M : Medium) (hρ : ρ₁ ≤ ρ) : M.within ρ₁ ⊆ M.within ρ :=
  fun _ hy => M.mem_within.mpr ((M.mem_within.mp hy).trans hρ)

theorem Flat.mono (h : Flat 𝒰 M G α ρ) (hρ : ρ₁ ≤ ρ) : Flat 𝒰 M G α ρ₁ := by
  obtain ⟨C,hC⟩ := h.count
  refine ⟨⟨C,hC.mono fun i hi => le_trans ?_ hi⟩,fun w hw => h.riemann w (Window.mono hw hρ),
    fun f k hf hk => ?_⟩
  · exact_mod_cast Finset.card_le_card ((M i).within_mono hρ)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (h.flat f k (Window.mono hf hρ) (Window.mono hk hρ)) (fun _ => zero_le) fun i => ?_
    exact Finset.sum_le_sum_of_subset ((M i).within_mono hρ)

theorem Calm.mono (h : Calm 𝒰 M ρ σ τ) (hρ : ρ₁ ≤ ρ) : Calm 𝒰 M ρ₁ σ τ where
  fixed l φ hl hφ ε hε := by
    obtain ⟨δ,hδ,hd⟩ := h.fixed l φ (hl.mono hρ) (Window.mono hφ hρ) ε hε
    exact ⟨δ,hδ,hd.mono fun i hi T hT => hi T fun y hy => (hT y hy).trans hρ⟩
  faded l w φ f k hl hw hφ hf hk := h.faded l w φ f k (hl.mono hρ) (Window.mono hw hρ)
    (Window.mono hφ hρ) (Window.mono hf hρ) (Window.mono hk hρ)

theorem Way.mono (h : Way 𝒰 M ρ σ τ) (hρ : ρ₁ ≤ ρ) : Way 𝒰 M ρ₁ σ τ where
  toCalm := h.toCalm.mono hρ
  bounded l hl := h.bounded l (hl.mono hρ)

theorem Start.mono (h : Start 𝒰 M ρ σ) (hρ : ρ₁ ≤ ρ) : Start 𝒰 M ρ₁ σ where
  ahead f hf := by
    obtain ⟨τ,hτ,ht⟩ := h.ahead f (Window.mono hf hρ)
    exact ⟨τ,hτ.mono hρ,ht⟩
  behind f hf := by
    obtain ⟨τ,hτ,ht⟩ := h.behind f (Window.mono hf hρ)
    exact ⟨τ,hτ.mono hρ,ht⟩

theorem Local.mono (h : Local 𝒰 M G C₀ α ρ₀ ρ) (hρ : ρ₁ ≤ ρ) : Local 𝒰 M G C₀ α ρ₀ ρ₁ where
  flat := h.flat.mono hρ
  start κ hκ := (h.start κ (Window.mono hκ hρ)).mono hρ
  shells κ k hκ hk := h.shells κ k (Window.mono hκ hρ) hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Order
end
