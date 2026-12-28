module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Tag.Range

/-! Select the fixed regularized channel before choosing the
auxiliary probes. On any family visiting the required physical
scales it satisfies both estimates at each fixed positive depth. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag

open MeasureTheory Filter Critical Scaling Layer.Match Layer.Band
open Scaling.Equator.Window.Ramp.Budget.Plan.Scale (Growth)
open Layer.Band.Tree (combine extent)
open UniqueCFT.Report (Law)
open Piece (Row)
local notation "Ω" => SpinConfiguration 2

variable {I A : Type} [Fintype A] {ν : ProbabilityMeasure Ω}
    {ψ : RealTest} {e : Gain} {freq d ε s₀ s₁ α C K B D : ℝ}

theorem Match.mono {η : ℝ} {L : ℕ} {P Q : Sensor A 0 L}
    (h : Match ν η P Q) (hd : η ≤ d) : Match ν d P Q :=
  ⟨fun i => (h.global i).trans hd,fun V v hv i hi => (h.localAll V v hv i hi).trans hd⟩

theorem ideal_eq {S : LatticeFamily} {L : ℕ} (ν : ProbabilityMeasure Ω)
    (hS : IsRawField S) (hψ : Stair.Interior ψ)
    {f : I → RealTest} (hf : ∀ i, Stair.Interior (f i))
    (R : Vector I → Law A) (hR : ∀ a, Continuous fun x => (R x).mass a)
    {Q : Sensor (A × Bits) 0 L}
    (hq : ∀ σ i, Q.read σ i = channel e R freq (fun k => Bump.scale ν L *
      S (Bump.mesh L) σ (Bump.translate i (componentTest (N := 2) k.2 (tests ψ f k.1))))) :
    Q = ideal ν ψ f R hR e freq L := by
  cases Q
  congr 1
  exact funext fun σ => funext fun i => (hq σ i).trans
    (ideal_read ν ψ f R hR e freq hS hψ hf L σ i).symm

variable [MeasurableSpace A] {q r : ℕ} {f : Row q r → RealTest} {R : Vector (Row q r) → Law A}

theorem Fits.target (h : Fits ν ε f R e d) (hr : Rates ν K B D) (ha : Growth ν α C)
    (ht : Current.BoundedTwist) (hp : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x)
    (hs₀ : 0 < s₀) (hs₁ : s₀ ≤ s₁) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ {J : Type} [Fintype J] (g : J → RealTest),
    ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, ∀ {l : Filter ℕ},
      (∀ k : ℕ, ∀ᶠ L in l, Ready ν s₀ s₁ g m z t ((combine m)^[k] L)) →
      ∀ n : ℕ, ∀ᶠ L in l,
      Match ν d (Tree.iterate (update ψ f R e freq g m z t)
        (ideal ν ψ f R h.continuous e freq L) n).output
        (ideal ν ψ f R h.continuous e freq (combine (extent m n) L)) := by
  obtain ⟨freq₀,h₀,hu⟩ := Stair.uniform hr ha ht hp hn e.pos
  refine ⟨freq₀,h₀,fun u hu₀ hu₁ => ?_⟩
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,hc⟩ := hu u hu₀ hu₁
  obtain ⟨K',hk⟩ := h.channel_stable u
  have hη := lt_min h.margin hδ
  obtain ⟨t,ht₀,ht₁,hp'⟩ :=
    range h.continuous ha.free hc hlo hhi hs₀ hs₁ hη f hk
  refine ⟨t,ht₀,ht₁,?_⟩
  intro J _ g
  filter_upwards [hp' g] with m hm z
  intro l hg n
  filter_upwards [Passes.eventually h.continuous (hm z) hη.le (min_le_right _ _) hg n] with L hL
  exact hL.mono (min_le_left _ _)

theorem Fits.posterior (h : Fits ν ε f R e d) {S : LatticeFamily}
    (hS : IsRawField S) (hψ : Stair.Interior ψ) (freq : ℝ) :
    ∀ᶠ L : ℕ in atTop, ∀ Q : Sensor (A × Bits) 0 L,
      Match ν d Q (ideal ν ψ f R h.continuous e freq L) →
      ∀ j : ℕ, 4 ≤ j → Q.Small j (domain j) ε := by
  filter_upwards [h.passes hS ψ freq] with L hl Q hq j hj
  exact hl j hj _ Q (ideal_read ν ψ f R h.continuous e freq hS hψ h.zero L)
    (hq.localAll _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Tag
