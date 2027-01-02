module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Probe.Station
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldPrint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.Below

/-! At a fixed order the same stationary arc can be evaluated at arbitrarily small positive width. The book and the dual are identical, so the insertion field does not change. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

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
open Speed.Depth.Chain.Scale.Cap.Physical (period_basis period_reading period_boundary)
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
    {α : ℝ} {W : Fields a α}
    {P a₀ a₁ price q : ℝ} {κ ι : Type} [Fintype κ] [Fintype ι]
    [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [FiniteDimensional ℝ (low Q Δ P)] {β j l₀ : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label a₀ a₁ →₀ ℝ} {d : κ → Outside →₀ ℝ}
    {w : Neutral s}
    {f : Flow.Grade.Template σ e u y a₀ a₁ q β j c d price}
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    {ν : Collision.State} {S : LatticeFamily} {g : RealTest}
    {he : Low.Outer v} {z : Selection.Return.Local.Level s he 3} {p : Projection z}
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hg : g ≠ 0) (hQ : Q ∈ clusterLaws ν S g)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : f.spacious) (hr : f.PointRows) (hc : W.seed.Cubic) (hl : 0 < l₀)
    (heq₀ : Stress.Fixed.Construction.Mesh.Root.Block.width m = β^l₀)
    (hΔ : Δ < 1) (hi : Low.Inner v)
    {η : Flow.Wide} {h : Flow.Slot.Room f.frame (1/3) η (f.frame.ratio.val^3)}
    {x : (Fin r → ℝ) → Table.Map f.frame.Tone} {n M : ℕ} {hn : n ≤ M}
    {φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n}
    {ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1)}
    {Y : Matrix (Fin r) (Fin r) (Letter.Period.Separated.Quotient a.drift M)}
    (b : Station p w W hn φ ψ h f.result.solution x Y)
    (hb : b.sheet.book = f.book) (hB : b.Printed D X)

open Precision.Seed.Bare.Rooted (FieldPrint chart_below)
open Acceleration.Start.Realization.Probe (periodRoom station_above)
open Speed.Depth.Chain.Scale.Cap.Physical (period_bare)
variable (hF : FieldPrint f W D X)

include hν hS hg hQ ha hs hr hc hl heq₀ hΔ hi hb hB hF

theorem narrow_station {μ : Flow.Wide} (hμ : 0 < μ.val) (hu : μ.val ≤ 1/10) :
    ∃ x₀, ChartPrint f.gain a.drift X M μ x₀ ∧
      ∃ b₀ : Station p w W hn φ ψ (periodRoom f hu) f.result.solution (f.gain.down ∘ x₀)
        (period_basis W w M f),
        b₀.sheet.book = b.sheet.book ∧ b₀.sheet.dual = b.sheet.dual := by
  let _ : Nonempty κ := f.nonempty
  obtain ⟨d₀⟩ := f.weighted
  have hm := period_bare W w f hF.dual hF.words hν hS hg hQ hΔ he hi ha hs hr hc hl heq₀
  obtain ⟨x₀,hx⟩ := chart_below d₀ a.experiment.zero hF.base M
    (I := a.inverse) (fun i _ => ⟨_,hm i⟩) hμ hu
  obtain ⟨b₀,hb₀,hB₀⟩ := station_above W w f hF.dual hF.words p hν hS hg hQ ha hs hr hc hl
    heq₀ hu hn hx φ ψ b.agrees
  exact ⟨x₀,hx,b₀,hb₀.trans hb.symm,hB₀.dual.trans hB.dual.symm⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
