module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Mask.Pass.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Precision

/-! The frequency is fixed before choosing the letter tolerance
and the regularization cap. For large block widths the missing
central term fits within half of the letter budget. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask

open MeasureTheory Filter Critical Scaling Layer.Match Layer.Band
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Layer.Band.Tree (combine extent)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open Piece (Row)
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] [MeasurableSpace A] {ν : ProbabilityMeasure Ω}
    {ψ : RealTest} {e : Tag.Gain} {d ε s₀ s₁ α C K B D Δ : ℝ} {q r : ℕ}
    {f : Row q r → RealTest} {R : Tag.Vector (Row q r) → Law A}

theorem precise (h : Tag.Fits ν ε f R e d) (hr : Rates ν K B D) (ha : Growth ν α C)
    (ht : Current.BoundedTwist) (hp : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) (hΔ : Δ < 3/4) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ δ T : ℝ, 0 < δ → 0 < T →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest),
    ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ {l : Filter ℕ},
      (∀ k : ℕ, ∀ᶠ L in l, Tag.Ready ν s₀ s₁ g m z t ((combine m)^[k] L)) →
      ∀ n : ℕ, ∀ᶠ L in l,
      Tag.Match ν (min d δ) (Tree.iterate (update ψ f R e freq g m z t)
        (Tag.ideal ν ψ f R h.continuous e freq L) n).output
        (Tag.ideal ν ψ f R h.continuous e freq (combine (extent m n) L)) := by
  obtain ⟨freq₀,h₀,hu⟩ := Stair.uniform hr ha ht hp hn e.pos
  refine ⟨freq₀,h₀,?_⟩
  intro freq hf hf' δ T hδ hT
  obtain ⟨δ₀,lo,hi,hδ₀,hlo,hhi,hc⟩ := hu freq hf hf'
  obtain ⟨K',hk⟩ := h.channel_stable freq
  let η := min (min d δ) δ₀
  have hη : 0 < η := lt_min (lt_min h.margin hδ) hδ₀
  obtain ⟨t,ht₀,ht₁,ht₂,hq⟩ := hc.capped ha.free hlo hhi
    hs₀ hs₁ (half_pos hη) hT (Tag.menu ψ f) Prod.snd hk
  refine ⟨t,ht₀,ht₁,ht₂,?_⟩
  intro J _ g
  obtain ⟨K'',hK⟩ := h.stable
  have hv := distance ψ f e freq g hK ht₀ ht₁ (hΔ.trans (by norm_num)) (half_pos hη)
  filter_upwards [Tag.passes_of_calibrated h.continuous ha.free hq g,hv] with m hm hd
  intro z l hg n
  filter_upwards [Filter.eventually_all.mpr
    (fun k : Fin (n+1) => hg k)] with L hl
  have hh := visit h.continuous (hm z) hd hη.le (min_le_right _ _) n
    (fun k hk => hl ⟨k,Nat.lt_succ_of_le hk⟩)
  exact hh.mono (min_le_left _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart.Mask
