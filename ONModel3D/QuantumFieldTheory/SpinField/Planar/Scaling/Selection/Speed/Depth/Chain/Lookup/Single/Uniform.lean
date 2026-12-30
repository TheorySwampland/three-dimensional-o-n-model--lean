module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Masked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Rate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Masked
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.NormNum

/-! Calibration persists through arbitrary restarts of the actual masked
reader. Every allowed step uses the same balanced terminal table. -/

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

theorem masked_match (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : Tag.Fits ν ε f R e d) (hψ : Stair.Interior ψ)
    {J : Type} [Fintype J] {g : J → RealTest} {m L : ℕ} {freq z t η δ : ℝ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)} {P : ℕ → Prop}
    (hp : Passes ν ψ f R h.continuous e freq g m z t η δ (1/2) 2 D) (hb : Balanced D)
    (hη : 0 ≤ η) (hδ : η ≤ δ) (hg : ∀ n, P n → Tag.Ready ν (1/2) 2 g m z t (radius m L n))
    (n : ℕ) :
    let W := Lookup.masked hν hS h hψ P freq g m z D L n
    Tag.Aligned (radius m L n) W.read ∧
      Tag.Match ν η W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) ∧
      Near η W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) := by
  have hi (s : ℕ) := Tag.ideal_calibrated ν ψ f R h.continuous e freq s
  induction n with
  | zero =>
    simp only [Lookup.masked,report,Tagged.original hν hS h hψ freq,radius]
    exact ⟨(hi L).aligned,Chain.exact_match _ hη,Near.refl _ hη⟩
  | succ n ih =>
    let W := Lookup.masked hν hS h hψ P freq g m z D L n
    by_cases hn : P n
    · have hw := (hi _).marked ih.1 ((ih.2.1.global 0).trans hδ)
      have hx := hp (hg n hn) hw
      have ha := Lookup.aligned ψ f g m z (P := W) hb ih.1 0
      simp only [Lookup.masked,report,hn,↓reduceIte,Lookup.rule]
      exact ⟨ha,hx⟩
    simp only [Lookup.masked,report,hn,↓reduceIte,Tagged.original hν hS h hψ freq]
    exact ⟨(hi _).aligned,Chain.exact_match _ hη,Near.refl _ hη⟩

theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hψ : Stair.Interior ψ)
    (h₀ : 0 < ψ 0) (hn : ∀ x, 0 ≤ ψ x) (hΔ : Δ < 3/4) (e : Tag.Gain) :
    ∃ freq₀ : ℝ, 0 < freq₀ ∧ ∀ freq : ℝ, 0 < freq → freq ≤ freq₀ →
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] {q r : ℕ} {f : Piece.Row q r → RealTest}
      {R : Tag.Vector (Piece.Row q r) → Law A} {ε d : ℝ} (h : Tag.Fits ν ε f R e d),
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
        Tag.Match ν (min d τ) W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) ∧
        Near (min d τ) W (Tag.ideal ν ψ f R h.continuous e freq (radius m L n)) := by
  obtain ⟨K,B,D,α,C,hr,hg⟩ := Tagged.rate hν
  obtain ⟨freq₀,hfreq,hu⟩ := prepare hr hg Current.bounded_twist h₀ hn
    (show (0:ℝ) < 1/2 by norm_num) (show (1:ℝ)/2 ≤ 2 by norm_num) hΔ e
  refine ⟨freq₀,hfreq,?_⟩
  intro freq hf hf' A _ _ q r f R ε d h τ T hτ hT
  obtain ⟨t,ht,ht₁,ht₂,η,δ,hη,hδ,hmin,hq⟩ := hu freq hf hf' h τ T hτ hT
  refine ⟨t,ht,ht₁,ht₂,?_⟩
  intro J _ g
  obtain ⟨H,hH,ξ,hξ,hh⟩ := hq g
  refine ⟨H,hH,ξ,hξ,?_⟩
  intro U L hU hb hx
  filter_upwards [hh U hU hx] with m hm
  intro z L' P hP n
  have ha := masked_match hν hS h hψ hm hb hη.le hδ hP n
  exact ⟨ha.1,ha.2.1.mono hmin,Near.mono ha.2.2 hmin⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Single
