module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Extension
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Grade.Height

/-! The ordinary detector and its measured period give an analytic extension of the response on the higher sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period (StationaryCoordinates)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram Book)
open MvPowerSeries

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (w : Fields a α)
    {R : Spacing} {q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ 44)] {b j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ 44)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal 44)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label (R.val/32) (R.val/16) →₀ ℝ} {d : κ → Outside →₀ ℝ}

open Letter.Period (Neutral)
open Flow.Joint.Change (array realArray localColumn transition)
open Flow.Slot (table)
open Letter.Period.Magnetic.Germ (sample)
open scoped Matrix

open Flow.Mark (Book view Trace observe)
open Eliminate (averaged)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Radial.Magnetic.Word.Profile (reduce)

variable (n : Neutral s)
    (f : Template σ e u y R q b 1 (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d))
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame w.form (D z) = z) (hX : f.book.Printed w.form D f.frame X)
    {r₀ : ℝ} {η : Flow.Wide} (h : Flow.Slot.Room f.frame r₀ η (f.frame.ratio.val^3))
    (p : Flow.Slot.Placement f.frame r₀)

local notation "S₀" => Flow.Invariant.spread σ e u
local notation "P₀" => Flow.Invariant.fold σ e u

open Flow.Joint.Arc (Bare Match)

variable {ρ ζ : Type} [Fintype ρ] [Fintype ζ]
    [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ] [MeasurableSpace ζ] [DiscreteMeasurableSpace ζ]
    {P t₀ t₁ price : ℝ} [FiniteDimensional ℝ (low Q Δ P)]
    {ε : OrthonormalBasis ρ ℝ (low Q Δ P)}
    {ψ : OrthonormalBasis ζ ℝ (sector σ.system σ.orthogonal P)}
    {c₀ : ρ → Label t₀ t₁ →₀ ℝ} {d₀ : ρ → Outside →₀ ℝ}
    (g : Flow.Grade.Template σ ε ψ y t₀ t₁ q (width m) j c₀ d₀ price)
    {Y : Flow.Family → MvPowerSeries (Fin r) ℝ}


variable [Nonempty κ] [Nonempty ρ] {ν : Collision.State} {S : LatticeFamily} {φ : RealTest}
    {θ : Flow.Wide}

set_option maxHeartbeats 2500000 in
include hd hX h p in
theorem Template.high_extension (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (he : width m = b^l)
    (hu : η.val ≤ 1/10) (hθ : 0 < θ.val) (hw : θ.val < η.val)
    (h₀ : ∀ (v : Flow.Wide) i, constantCoeff (Print.scaled f.frame X v.val i) =
      f.frame.slice (table f.result) v.width i)
    (h₁ : ∀ (v : Flow.Wide) i, constantCoeff (Print.scaled g.frame Y v.val i) =
      g.frame.slice g.result.table v.width i)
    (hF : ∀ M, Bare f.result.solution a.drift a.inverse X M (f.cubic w n M))
    (hG : ∀ M, Bare g.result.solution a.drift a.inverse Y M (graded w n M g))
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hf : φ ≠ 0) (hQ : Q ∈ clusterLaws ν S φ)
    (ho : Low.Outer v)
    (hm : ∀ M, ∃ H : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M),
      Hᵀ = H ∧ H * a.measured M n.increment = (a.measured M n.increment)ᵀ * H ∧
      H.map (Letter.Period.Separated.residue a.experiment.zero) = 1)
    (hD : ∃ L, AnalyticAt ℝ L (f.frame.slice (table f.result) η.width) ∧
      Flow.Joint.Arc.Reads a.drift (table f.result) X η L) :
    g.gain.Extends a.drift Y θ := by
  obtain ⟨L,hL,hR⟩ := hD
  obtain ⟨ha⟩ := f.high_match w n hd hX h p g hc hl he (hθ.trans hw) hu h₀ hF hG
  exact g.gain.extension s a n hν hS hf hQ ho hm ha g.result.valid.fit hu hθ hw h₀ h₁
    (Flow.Grade.transition_analytic f.result g h p) hL hR

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
