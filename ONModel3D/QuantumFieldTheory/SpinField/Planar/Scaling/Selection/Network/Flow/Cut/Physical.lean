module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut.Applied
import Mathlib.Tactic.Linarith

/-! The reference spectrum, continuous marked readings, and ordinary window estimates imply uniform quantitative high and parity bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut

open Critical Filter MeasureTheory
open Letter.Packet.Field.Annulus.Symmetry.Physical (Sample)
open Equator.Rigid (normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)

variable {I : Type*} {H : I → Type*}
    [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
    {l : Filter I} {a : ∀ i, Label → H i} {v : ∀ i, H i} {W : ∀ i, Submodule ℝ (H i)}

variable {Q : FieldLaw 2} {Δ B D γ γe r : ℝ} {ν : Collision.State}
    {κ Y Ω : Type*} [Fintype κ] [MeasurableSpace Ω] [l.NeBot]
    [∀ i, CompleteSpace (H i)] {T : ∀ i, H i →L[ℝ] H i} {c d : κ → Combination}
    {μ : I → Measure Ω} {test : ∀ i, (Ω → ℝ) → H i → Prop}
    {X : I → Y → Ω → ℝ} {z : ∀ i, Y → H i} {z₀ : Y → space Q Δ}

local notation "K" => normalizedKernel Q

/-- The height and ratio can be chosen after the two low exponents.
All inputs concerning nearby laws are stated on scalar observations,
vacuum, parity and the radial contraction for clipped windows. -/
theorem physical (s : Spectrum Q Δ) (ha : Sample ν K) (g : Margin Q Δ γ γe)
    (hB : 1 < B) (hD : 2 ≤ D) (hr : 0 < r) (hh : r < (B⁻¹)^D)
    (h : Stable l r T (radial K Δ B) (fun i => evaluate (a i)) (reference Q Δ) c d)
    (hw : Window l (fun i => evaluate (a i)) (reference Q Δ) μ test X z z₀)
    (hp : Parity l a v W) (hx : ∀ᶠ i in l, T i (v i) = v i)
    (hi : ∀ᶠ i in l, ∀ y ∈ W i, T i y ∈ W i) :
    ∃ (m : ℕ) (L C : ℝ) (f : ∀ i, Fin m → H i), 0 ≤ L ∧ 1 ≤ C ∧
      ∀ᶠ i in l, Estimate (T i) (v i) (W i) (f i) ((B⁻¹)^D)
        ((B⁻¹)^γ) ((B⁻¹)^γe) L C ∧ ∀ j, Bounded (test i) L (f i j) := by
  obtain ⟨hq,hθ,he⟩ := g.rates hB hD hh
  obtain ⟨δ,hδ,hgap⟩ := g.gap
  obtain ⟨p,h₁,h₂⟩ := g.gap_even
  exact h.bounded hw hr hh hq hθ he
    (high s hB (by linarith only [hD] : 0 ≤ D) (reference_dense Q Δ))
    (vacuum_removal s hB g.positive hδ hgap (hp.mono fun _ hi => hi.1))
    (even_removal s hB ha g.even h₁ h₂ hp) hx hi

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Cut
end
