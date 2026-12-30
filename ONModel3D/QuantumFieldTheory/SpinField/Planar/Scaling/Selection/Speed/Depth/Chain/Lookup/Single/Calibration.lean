module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Uniform

/-! Calibration for a given finite alphabet follows from the uniform frequency choice. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Letter Recovery.Layer.Match Recovery.Letter.Restart
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d Δ : ℝ}

theorem calibration (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hΔ : Δ < 3/4) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ τ T : ℝ, 0 < τ → 0 < T → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧
    ∀ {J : Type} [Fintype J] (g : J → RealTest), ∃ H > (0:ℝ), ∃ ξ > (0:ℝ),
    ∀ (D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)) {B : ℝ},
      Draw.Stable D B → Balanced D →
      (∀ x, ‖x‖ ≤ H → ∀ a, |(D x).mass a -
        (Normalize.table J t (Tag.channel e R freq) x).mass a| ≤ ξ) →
      ∀ᶠ m : ℕ in atTop, let z := (width m:ℝ)^Δ
      ∀ L : ℕ, ∀ P : ℕ → Prop, (∀ n, P n → Tag.Ready ν (1/2) 2 g m z t (radius m L n)) →
      ∀ n : ℕ, let W := Lookup.masked hν hS h hψ P freq g m z D L n
        Tag.Aligned (radius m L n) W.read ∧
        Tag.Match ν (min d τ) W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) := by
  obtain ⟨a,ha,hu⟩ := uniform hν hS hψ h₀ hn hΔ e
  refine ⟨a,ha,?_⟩
  intro freq hf hf' τ T hτ hT
  obtain ⟨t,ht,ht₁,ht₂,hq⟩ := hu freq hf hf' h τ T hτ hT
  refine ⟨t,ht,ht₁,ht₂,?_⟩
  intro J _ g
  obtain ⟨H,hH,ξ,hξ,hh⟩ := hq g
  refine ⟨H,hH,ξ,hξ,?_⟩
  intro D L hD hb hx
  filter_upwards [hh D hD hb hx] with m hm
  intro z L' P hP n
  exact ⟨(hm L' P hP n).1,(hm L' P hP n).2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
