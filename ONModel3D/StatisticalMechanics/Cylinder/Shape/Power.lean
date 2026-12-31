module

public import ONModel3D.StatisticalMechanics.Cylinder.Infrared.Definition

/-! A variable power in the spectral error. We compare the size of the
field window with this power before choosing the common field exponent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape

open Filter
open Excess (lower upper)

def Power (N : ℕ+) (β ρ m : ℝ) (r : ℕ) [NeZero r] (δ a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ L in widths, ∀ t ∈ Set.Icc (lower δ L) (2 * upper δ L),
    ∀ (i : Fin N) (k : Frequency), fundamental L r k →
      |scaledSpectrum N L β ρ m r t i k - target r t i k| ≤ C / (L.val:ℝ)^a ∧
      |scaledSpectrum N L β ρ m r t i k| ≤ C * upper δ L / height k ^ 2

variable {N : ℕ+} {β ρ m δ a : ℝ} {r : ℕ} [NeZero r]

theorem power_half : Power N β ρ m r δ (1/2) ↔ Peaks N β ρ m r δ := by
  simp only [Power,Peaks,Real.sqrt_eq_rpow]

theorem Power.rough (h : Power N β ρ m r δ a) : Rough N β ρ m r δ := by
  obtain ⟨C,hC,h⟩ := h
  exact ⟨C,hC,h.mono fun _ h t ht i k hk => (h t ht i k hk).2⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Shape
end
