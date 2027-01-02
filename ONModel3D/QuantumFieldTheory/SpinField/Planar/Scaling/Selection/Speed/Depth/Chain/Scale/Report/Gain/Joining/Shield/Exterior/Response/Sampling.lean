module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Exterior.Response.Order
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Axis.Mixed.Result

/-! Choose the physical projection before the direction. Every stationary curve through the origin is read with that projection in all orders. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe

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
open Precision.Seed.Bare.Rooted (ChartPrint FieldPrint)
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
    [FiniteDimensional ℝ (low Q Δ P)] {β j l₀ : ℕ}
    {σ : Flow.Spectrum Q Δ} {e : OrthonormalBasis κ ℝ (low Q Δ P)}
    {u : OrthonormalBasis ι ℝ (sector σ.system σ.orthogonal P)}
    {y : OrthonormalBasis (Fin r) ℝ (fixedEigen σ.system σ.orthogonal 3)}
    {c : κ → Label a₀ a₁ →₀ ℝ} {d : κ → Outside →₀ ℝ}
    (w : Neutral s)
    (f : Flow.Grade.Template σ e u y a₀ a₁ q β j c d price)
    {D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ)}
    {X : Flow.Family → MvPowerSeries (Fin r) ℝ}
    (hF : FieldPrint f W D X)
    {ν : Collision.State} {S : LatticeFamily} {g : RealTest}
    {he : Low.Outer v} {z : Level s he 3} (p : Projection z)
    (hν : IsFreeBoundaryState NonGaussian.betaChi ν) (hS : IsRawField S)
    (hg : g ≠ 0) (hQ : Q ∈ clusterLaws ν S g)
    (ha : Selection.Return.Local.Smooth.Available s)
    (hs : f.spacious) (hr : f.PointRows) (hc : W.seed.Cubic) (hl : 0 < l₀)
    (heq₀ : Stress.Fixed.Construction.Mesh.Root.Block.width m = β^l₀)
    {η : Flow.Wide} (hη : η.val ≤ 1/10)
    {x : (Fin r → ℝ) → Table.Map f.frame.Tone}

variable {τ : Type} [Fintype τ] {g₀ : τ → (Fin r → ℝ) → ℝ}
    (hi : Letter.Stationary.Generates (fun i => complexSeries (Fin r) (a.drift i)) g₀)
    (hG : ∀ i, AnalyticAt ℝ (g₀ i) 0)
    (hx : ∀ n, ChartPrint f.gain a.drift X n η x)
    {B : (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    (hB : Driven a.drift a.inverse (fun m => period_basis W w m f) B)
    (hinner : Low.Inner v) (hΔ : Δ < 1)
open Letter.Period.Magnetic.Axis.Mixed (Laws arc_laws)

def AtOrder (D : Module.End (MvPowerSeries (Fin r) ℝ) (κ → MvPowerSeries (Fin r) ℝ))
    (X : Flow.Family → MvPowerSeries (Fin r) ℝ)
    (hη : η.val ≤ 1/10) (x : (Fin r → ℝ) → Table.Map f.frame.Tone)
    (γ v₀ : ℝ → Fin r → ℝ) (n : ℕ) : Prop :=
  ∃ (φ : QuotientRing (Fin r) a.drift (n+1) →ₐ[ℝ] RealJet n)
    (ψ : QuotientRing (Fin r) a.drift (n+2) →ₐ[ℝ] RealJet (n+1))
    (b : Station p w W (Nat.le_succ n) φ ψ (periodRoom f hη) f.result.solution
      (f.gain.down ∘ x) (period_basis W w (n+1) f)),
    b.sheet.book = f.book ∧ b.Printed D X ∧ Sampled γ ψ ∧
    (∀ i, jet n (fun t => v₀ t i) =
      ((Letter.Period.Separated.along (Nat.le_succ n) φ).mapMatrix (period_basis W w (n+1) f) *ᵥ
        Insertion.velocity a ψ) i) ∧
    Laws p w W.spectrum W.seed W.ratio
      (Selection.Return.Local.Response.lower a (n+2) ψ)

include hF hν hS hg hQ ha hs hr hc hl heq₀ hi hG hx hB hinner hΔ

theorem one_projection (he : Low.Outer v) :
    ∃ (l : Selection.Return.Local.Level s he 3) (p₀ : Selection.Return.Local.Projection l),
    ∀ (γ v₀ : ℝ → Fin r → ℝ), γ 0 = 0 → AnalyticAt ℝ γ 0 →
      (∀ᶠ t : ℝ in 𝓝 0, (fun i => g₀ i (γ t)) = 0) →
      v₀ =ᶠ[𝓝 0] velocity B γ → ∀ n, AtOrder W w f p₀ D X hη x γ v₀ n := by
  obtain ⟨l,⟨p₀⟩⟩ := Selection.Return.Local.resolution s he hinner 3 le_rfl
  refine ⟨l,p₀,fun γ v₀ h₀ hγ hstat hline n => ?_⟩
  have hv := (analytic_velocity hB.analytic hγ h₀).congr hline.symm
  have ht : Tendsto id (𝓝[≠] (0:ℝ)) (𝓝[≠] 0) := tendsto_id
  obtain ⟨φ,ψ,b,hb,hP,hψ,hz⟩ := observed_station W w f hF p₀ hν hS hg hQ ha hs hr hc hl
    heq₀ hη hi hG hγ h₀ ht (hstat.filter_mono nhdsWithin_le_nhds) hx hB hv hline n
  exact ⟨φ,ψ,b,hb,hP,hψ,hz,arc_laws W.prepared p₀ w W.positive.le hΔ hν hS hg hQ
    n (by omega) (Selection.Return.Local.Response.lower a (n+2) ψ)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
