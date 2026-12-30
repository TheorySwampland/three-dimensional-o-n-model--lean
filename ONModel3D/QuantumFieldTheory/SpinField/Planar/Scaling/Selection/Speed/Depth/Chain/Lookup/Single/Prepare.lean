module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Pass
import Mathlib.Tactic.NormNum

/-! Choose the frequency before the requested matching precision and
the auxiliary windows. The per-step budget also controls the input
marker required by the following step. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single

open Critical Filter MeasureTheory
open Recovery.Letter Recovery.Letter.Restart Recovery.Layer.Match
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable {ν : State} {ψ : RealTest} {Δ s₀ s₁ α C K B D : ℝ}

theorem prepare (hr : Rates ν K B D) (ha : Growth ν α C)
    (ht : Current.BoundedTwist) (hp : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (hΔ : Δ < 3/4) (e : Tag.Gain) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ} {f : Piece.Row q r → RealTest}
      {R : Tag.Vector (Piece.Row q r) → Law A} {ε d : ℝ} (h : Tag.Fits ν ε f R e d),
    ∀ τ T : ℝ, 0 < τ → 0 < T → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧
    ∃ η δ : ℝ, 0 < η ∧ η ≤ δ ∧ η ≤ min d τ ∧
    ∀ {J : Type} [Fintype J] (g : J → RealTest), ∃ H > (0:ℝ), ∃ ξ > (0:ℝ),
    ∀ (U : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) {L : ℝ},
      Draw.Stable U L →
      (∀ x, ‖x‖ ≤ H → ∀ a, |(U x).mass a -
        (Normalize.table J t (Tag.channel e R freq) x).mass a| ≤ ξ) →
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
        Passes ν ψ f R h.continuous e freq g m z t η δ s₀ s₁ U := by
  obtain ⟨freq₀,h₀,hu⟩ := Stair.uniform hr ha ht hp hn e.pos
  refine ⟨freq₀,h₀,?_⟩
  intro freq hf hf' A _ _ q r f R ε d h τ T hτ hT
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,hc⟩ := hu freq hf hf'
  obtain ⟨_,hk⟩ := h.channel_stable freq
  let η := min (min d τ) δ
  have hη : 0 < η := lt_min (lt_min h.margin hτ) hδ
  obtain ⟨t,ht₀,ht₁,ht₂,hq⟩ := pass (f := f) ha.free h.continuous hc hlo hhi hs₀ hs₁ hk
    (hΔ.trans (by norm_num)) hη hT
  exact ⟨t,ht₀,ht₁,ht₂,η,δ,hη,min_le_right _ _,min_le_left _ _,hq⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
