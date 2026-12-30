module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Series
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Fit.Calibrate

/-! The information fixed when selecting the fine
alphabet suffices for every subsequent step. Both ends of the
tested interval use that same grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit

open MeasureTheory Filter StatisticalMechanics NonGaussian Critical
open Recovery.Letter
open Piece (Row Heights Index)
open Quantize (Plan)
open Recovery.Layer.Band.Tree (grouped combine)
open Recovery.Layer.Match
open Ladder.Cross (Layout)
open Degrade (span Alphabet)
open Lookup.Single (Near)
open UniqueCFT.Report (Law)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {q r n N j k l : ℕ}
    {ε η δ d m b a Δ ξ τ : ℝ} {X : Layout ν δ q r m} {e u v : Tag.Gain}
    {H : Type} [Fintype H] [MeasurableSpace H] [MeasurableSingletonClass H]
    {S : Plan H (volume : Measure (Heights q))}
    {f : Row q r → RealTest} {R : Piece.Vector q r → Law (Alphabet S r)}
    {Φ : LatticeFamily} {ψ : RealTest}

open Carrier.Common (HarmonicStart)
open Restart.Symmetry (Group3 Adapted)

structure Setup (X : Layout ν δ q r m) (S : Plan H (volume : Measure (Heights q)))
    (N : ℕ) (e u : Tag.Gain) (ε d b : ℝ) (f : Row q r → RealTest)
    (R : Piece.Vector q r → Law (Alphabet S r)) : Prop where
  budget : Budget X d e
  precision : Precision X N e d b
  fine : Fine X S e u N
  fitted : Tag.Fits ν ε f R e b
  samples : Samples ν S m b f R
  gap : X.narrow.depth + X.middle.W.start ≤ N
  aligned : Cell.Aligned q r (span 1 N)

set_option synthInstance.maxSize 512 in
theorem setup (hν : IsFreeBoundaryState betaChi ν) (hδ : δ ≤ ε)
    (hg : Guard ε d) (he : Budget X d e)
    (hn : X.narrow.depth + X.middle.W.start ≤ N) (ha : Cell.Aligned q r (span 1 N)) :
    ∃ (U : Finset unitInterval) (P : Plan ↥U (volume : Measure unitInterval))
      (u : Tag.Gain) (b : ℝ) (f : Row q r → RealTest)
      (R : Piece.Vector q r → Law (Alphabet (P.power (Index q)) r))
      (ρ : Group3 →* Equiv.Perm (Alphabet (P.power (Index q)) r)),
      Setup X (P.power (Index q)) N e u ε d b f R ∧ Adapted f R ρ ∧ HarmonicStart R := by
  obtain ⟨b,hb,hp⟩ := he.precision N
  obtain ⟨u,hu⟩ := he.front N
  obtain ⟨U,P,f,R,ρ,h₁,h₂,h₃,h₄,h₅,h₆⟩ := fitted hν hδ hg hb hp u
  exact ⟨U,P,u,b,f,R,ρ,⟨he,hp,⟨h₁,h₂,hu⟩,h₃,h₆,hn,ha⟩,h₄,h₅⟩

variable [Nonempty (Alphabet S r)]
    {Z : Type} [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]
    {T : Plan Z (volume : Measure (Heights q))}
    {K : Word (Alphabet S r × Tag.Bits) (span (span 1 N) j) → Law (Alphabet S r × Tag.Bits)}
    {P : Sensor (Alphabet S r × Tag.Bits) 0 l}

set_option synthInstance.maxSize 1024 in
theorem Setup.bridge (h : Setup X S N e u ε d b f R) (hν : IsFreeBoundaryState betaChi ν)
    (hΦ : IsRawField Φ) (hψ : Stair.Interior ψ) (hΔ : Δ < 3/4)
    (ht : Tagged X T e v Δ a (span 1 N) j) (hl : X.D.test.N ≤ l)
    (ha : Cell.Aligned q r l) (hz : Scales ν Δ e.val (span (span 1 N) j) l)
    (hi : Sample ν S m b f R l) (ho : Sample ν S m b f R (combine (span (span 1 N) j) l))
    (hq : Survey.Quiet (X.root.δ/2) (grouped P (span (span 1 N) j)) K)
    (hp : Near b P (Tag.ideal ν ψ f R h.fitted.continuous e ξ l))
    (hk : Near b (Path.row P K)
      (Tag.ideal ν ψ f R h.fitted.continuous e ξ (combine (span (span 1 N) j) l)))
    (hr : ∀ k ≤ j, Survey.Tracks ν q r (span (span 1 N) k) Δ a e.val P) :
    Path.Bridge X S T N j K ((markers T hΔ v r (span 1 N) m a).projected Prod.snd)
      ((words S hΔ u r).projected Prod.fst) P := by
  obtain ⟨hw,Q,hQ⟩ := calibrated hΦ hψ h.fitted h.samples hi hp
  have hy := (calibrated hΦ hψ h.fitted h.samples ho hk).1.mono h.precision.main
  exact Path.physical (markers T hΔ v r (span 1 N) m a) (words S hΔ u r) hν
    h.fine.ready ht.ready hl hq hy hw h.precision.base hQ h.precision.local_cost
    (h.fine.tests hν hΔ ha hz) (ht.near hν hΔ h.aligned hr)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder.Fit
end
