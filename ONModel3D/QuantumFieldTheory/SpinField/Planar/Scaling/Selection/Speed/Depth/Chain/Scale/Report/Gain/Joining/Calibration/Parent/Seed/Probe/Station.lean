module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe.Read
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.Elevated

/-! Recover the unweighted insertion in the fixed graded frame from the full observed period. -/

@[expose] public section
noncomputable section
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
    {P a₀ a₁ price q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {β j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label a₀ a₁ →₀ ℝ} {d : κ → Outside →₀ ℝ}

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
    (f : Flow.Grade.Template σ e u y a₀ a₁ q β j c d price)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame w.form (D z) = z) (hX : f.book.Printed w.form D f.frame X)

open Letter.Period.Magnetic.Insertion.Physical (IdentityAt reduce_to_station)
open Selection.Return.Local (Level Projection)
open Flow.Joint.Arc (Bare)

variable [Nonempty κ] {ν : Collision.State} {L : LatticeFamily} {φ : RealTest}
    {he : Low.Outer v} {z : Level s he 3} (p : Projection z)

set_option maxHeartbeats 2600000 in
include hd hX in
theorem period_bare_of_identity
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hL : IsRawField L)
    (hf : φ ≠ 0) (hQ : Q ∈ clusterLaws ν L φ)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : f.spacious) (hr : f.PointRows)
    (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (heq : width m = β^l)
    (M : ℕ) (hi : IdentityAt p n w f.result.solution (period_basis w n M f) D X) :
    Bare f.result.solution a.drift a.inverse X M (period_basis w n M f) := by
  let c := f.placement (1/3) le_rfl
  refine reduce_to_station p n w f.result.solution (period_basis w n M f)
    hν hL hf hQ ha c f.result.data (Flow.Grade.Fixed.spread σ e u)
    f.result.spread (period_boundary f hr) f.book_ends hd hX hs ?_ hi
  intro η h x hx hx₀ ht
  exact period_reading w n f hd hX h c hc hl heq M hx hx₀ ht

set_option maxHeartbeats 2600000 in
include hd hX in
theorem period_bare
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hL : IsRawField L)
    (hf : φ ≠ 0) (hQ : Q ∈ clusterLaws ν L φ)
    (hΔ : Δ < 1) (ho : Low.Outer v) (hi : Low.Inner v)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : f.spacious) (hr : f.PointRows)
    (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (heq : width m = β^l)
    (M : ℕ) :
    Bare f.result.solution a.drift a.inverse X M (period_basis w n M f) := by
  obtain ⟨z,⟨p⟩⟩ := Selection.Return.Local.resolution s ho hi 3 le_rfl
  refine period_bare_of_identity w n f hd hX p hν hL hf hQ ha hs hr hc hl heq M ?_
  intro η h x i hu ψ ψ' t ht
  exact ht.identity_actual hΔ hν hL hf hQ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
end
