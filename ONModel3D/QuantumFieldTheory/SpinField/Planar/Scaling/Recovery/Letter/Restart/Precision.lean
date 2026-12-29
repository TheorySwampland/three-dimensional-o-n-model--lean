module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Precision.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Target

/-! Choose the update after the frequency. Both the requested
accuracy of the letters and the cap on regularization are inputs
at this point. The resulting rule works at every fixed depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Filter Critical Scaling Layer.Match Layer.Band
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open Piece (Row)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] {ν : ProbabilityMeasure Ω}
    {ψ : RealTest} {e : Gain} {d ε s₀ s₁ α C K B D : ℝ} {q r : ℕ}
    {f : Row q r → RealTest} {R : Vector (Row q r) → Law A}

theorem Fits.precise (h : Fits ν ε f R e d) (hr : Rates ν K B D) (ha : Growth ν α C)
    (ht : Current.BoundedTwist) (hp : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ δ T : ℝ, 0 < δ → 0 < T →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest),
    ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, ∀ {l : Filter ℕ},
      (∀ k : ℕ, ∀ᶠ L in l, Ready ν s₀ s₁ g m z t ((combine m)^[k] L)) →
      ∀ n : ℕ, ∀ᶠ L in l,
      Match ν (min d δ) (Tree.iterate (update ψ f R e freq g m z t)
        (ideal ν ψ f R h.continuous e freq L) n).output
        (ideal ν ψ f R h.continuous e freq (combine (extent m n) L)) := by
  obtain ⟨freq₀,h₀,hu⟩ := Stair.uniform hr ha ht hp hn e.pos
  refine ⟨freq₀,h₀,?_⟩
  intro freq hf hf' δ T hδ hT
  obtain ⟨δ₀,lo,hi,hδ₀,hlo,hhi,hc⟩ := hu freq hf hf'
  obtain ⟨K',hk⟩ := h.channel_stable freq
  have hη := lt_min (lt_min h.margin hδ) hδ₀
  obtain ⟨t,ht₀,ht₁,ht₂,hq⟩ := hc.capped ha.free hlo hhi
    hs₀ hs₁ hη hT (menu ψ f) Prod.snd hk
  refine ⟨t,ht₀,ht₁,ht₂,?_⟩
  intro J _ g
  filter_upwards [passes_of_calibrated h.continuous ha.free hq g] with m hm z
  intro l hg n
  filter_upwards [Passes.eventually h.continuous (hm z) hη.le (min_le_right _ _) hg n] with L hL
  exact hL.mono (min_le_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
