module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.CubicRead
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Physical.Reduction

/-! The ordinary template reads the unweighted insertion on the given stationary coordinates. -/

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
    (f : Template σ e u y R q b j (averaged σ.system σ.orthogonal e c)
      (averaged σ.system σ.orthogonal e d))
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
theorem Template.bare_of_identity
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hL : IsRawField L)
    (hf : φ ≠ 0) (hQ : Q ∈ clusterLaws ν L φ)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : Flow.Room.Spacious f.frame f.tuning f.frame.bound) (hr : f.PointRows)
    (hc : w.seed.Cubic) {l : ℕ} (hl : 0 < l) (heq : width m = b^l)
    (M : ℕ) (hi : IdentityAt p n w f.result.solution (f.cubic w n M) D X) :
    Bare f.result.solution a.drift a.inverse X M (f.cubic w n M) := by
  let c := f.placement (1/3) le_rfl
  refine reduce_to_station p n w f.result.solution (f.cubic w n M)
    hν hL hf hQ ha c f.result.data (Flow.Invariant.spread σ e u)
    f.result.spread (f.physical_boundary hr) f.book_ends hd hX hs ?_ hi
  intro η h x hx hx₀ ht
  exact f.cubic_reading w n hd hX h c hc hl heq M hx hx₀ ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical
