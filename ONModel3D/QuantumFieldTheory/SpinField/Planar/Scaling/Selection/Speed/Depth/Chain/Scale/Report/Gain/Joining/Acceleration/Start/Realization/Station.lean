module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Cap.Physical.GradedBare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Print
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Registered

/-! Construct the actual station on the unpriced version of the selected chart, with the common dual and the very same book at each jet order. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization

open Critical Network
open Eliminate (low Label)
open Mobius.Table (Outside)
open Letter.Packet.Field
open Annulus.Symmetry (sector fixedEigen)
open Letter.Period (StationaryCoordinates Neutral)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Short.Free (Fields)
open Flow.Mark (gram Book)
open MvPowerSeries
open UniqueCFT.Rigidity.Arc (Jet RealJet QuotientRing complexSeries)
open Letter.Period.Magnetic.Insertion.Physical (Station construct)
open Selection.Return.Local (Level Projection)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Speed.Depth.Chain.Scale.Cap.Physical (graded graded_reading graded_boundary)
open Precision.Seed.Bare.Rooted (ChartPrint)
open Filter
open scoped Classical Topology Matrix

set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4096

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Low.Setup v r}
    {a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F}
    {α : ℝ} (W : Fields a α)
    {P a₀ a₁ price q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {j : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label a₀ a₁ →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (w : Neutral s)
    (f : Flow.Grade.Template σ e u y a₀ a₁ q (Stress.Fixed.Construction.Mesh.Root.Block.width m) j c d price)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hd : ∀ z, gram f.frame W.form (D z) = z) (hX : f.book.Printed W.form D f.frame X)
    {ν : Collision.State} {S : LatticeFamily} {g : RealTest}
    {he : Low.Outer v} {z : Level s he 3} (p : Projection z)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hg : g ≠ 0) (hQ : Q ∈ clusterLaws ν S g)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : f.spacious) (hr : f.PointRows) (hc : W.seed.Cubic)
    {η : Flow.Wide} (hη : η.val ≤ 1/10)
    {x : (Fin r → ℝ) → Table.Map f.frame.Tone}

theorem room (f : Flow.Grade.Template σ e u y a₀ a₁ q (Stress.Fixed.Construction.Mesh.Root.Block.width m) j c d price)
    (hη : η.val ≤ 1/10) : Flow.Slot.Room f.frame (1/3) η (f.frame.ratio.val^3) :=
  ⟨f.result.valid.fit,by norm_num,le_rfl,hη,pow_pos f.frame.ratio.property _,le_rfl⟩

include hd hX hν hS hg hQ ha hs hr hc

theorem station {n : ℕ} (hx : ChartPrint f.gain a.drift X n η x)
    (φ : QuotientRing (Fin r) a.drift n →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) a.drift (n+1) →ₐ[ℝ] RealJet (n+1))
    (heq : ∀ t, Germ.specialize φ t = Jet.project n (Germ.specialize ψ t)) :
    ∃ b : Station p w W le_rfl φ ψ (room f hη) f.result.solution (f.gain.down ∘ x)
        (graded W w n f), b.sheet.book = f.book ∧ b.Printed D X := by
  let t := f.gain.down ∘ x
  have ht : AnalyticAt ℝ t 0 := ((f.gain.down.analyticAt _).comp hx.analytic)
  have ht₀ : t 0 = f.frame.slice f.result.table η.width := by
    rw [show t 0 = f.gain.down (x 0) from rfl,hx.base,f.gain.down_slice]
  obtain ⟨v₁,hv⟩ := Selection.Return.Local.Response.exists_moves a (n+1) w
    hν hS hg hQ he ha le_rfl ψ
  have hm : Selection.Return.Local.Response.Moves a (n+1) w ψ (Insertion.velocity a ψ) := by
    rw [Insertion.speed w ψ v₁ hv]
    exact hv
  let j₀ := f.placement (1/3) le_rfl
  have hh := graded_reading W w f hd hX (room f hη) j₀ hc n ht ht₀ hx.ordinary
  obtain ⟨b,hb,hb'⟩ := construct p w W le_rfl φ ψ (room f hη) f.result.solution t
    (graded W w n f) j₀ f.result.data (Flow.Grade.Fixed.spread σ e u) f.result.spread
    (graded_boundary f hr) f.book_ends hd hX hs ht ht₀ hx.ordinary hh heq hm
  exact ⟨b,hb,hd,by rw [hb]; exact hX,hb'⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization
end
