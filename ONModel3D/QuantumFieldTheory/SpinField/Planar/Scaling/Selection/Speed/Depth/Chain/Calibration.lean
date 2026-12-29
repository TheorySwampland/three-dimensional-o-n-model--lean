module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Restart.Precision
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.NormNum

/-! The frequency precedes the accuracy and the auxiliary probes.
The resulting estimates apply to every trajectory with the indicated
admissible steps, uniformly in the elapsed number of steps. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain

open Critical Filter MeasureTheory NonGaussian Stress
open Recovery.Letter Recovery.Layer.Match Recovery.Letter.Restart
open Meet.Restart
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Report (Law)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A : Type} [Fintype A] [MeasurableSpace A]
    {q r : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain} {ε d Δ : ℝ}

theorem calibration (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hΔ : Δ < 3/4) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ τ T : ℝ, 0 < τ → 0 < T → ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t ≤ T ∧
    ∀ {J : Type} [Fintype J] (g : J → RealTest), ∀ᶠ m : ℕ in atTop,
      let z := (width m:ℝ)^Δ
      ∀ L : ℕ, ∀ P : ℕ → Prop, (∀ n, P n → Tag.Ready ν (1/2) 2 g m z t (radius m L n)) →
      ∀ n : ℕ, let W := masked hν hS h hψ P freq g m z t L n
        Tag.Aligned (radius m L n) W.read ∧
        Tag.Match ν (min d τ) W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := Tagged.rate hν
  obtain ⟨freq₀,hfreq,hu⟩ := Stair.uniform hr hg Current.bounded_twist h₀ hn e.pos
  refine ⟨freq₀,hfreq,?_⟩
  intro freq hf hf' τ T hτ hT
  obtain ⟨δ,lo,hi,hδ,hlo,hhi,hc⟩ := hu freq hf hf'
  obtain ⟨_,hk⟩ := h.channel_stable freq
  let η := min (min d τ) δ
  have hη : 0 < η := lt_min (lt_min h.margin hτ) hδ
  obtain ⟨t,ht,ht₁,ht₂,hq⟩ := hc.capped hν hlo hhi (show (0:ℝ) < 1/2 by norm_num)
    (show (1:ℝ)/2 ≤ 2 by norm_num) (half_pos hη) hT (Tag.menu ψ f) Prod.snd hk
  refine ⟨t,ht,ht₁,ht₂,?_⟩
  intro J _ g
  obtain ⟨_,hK⟩ := h.stable
  have hv := Mask.distance ψ f e freq g hK ht ht₁ (hΔ.trans (by norm_num)) (half_pos hη)
  filter_upwards [Tag.passes_of_calibrated h.continuous hν hq g,hv] with m hm hd
  intro z L P hP n
  have hx := masked_match hν hS h hψ (hm z) hd hη.le (min_le_right _ _) hP n
  exact ⟨hx.1,hx.2.mono (min_le_left _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain
