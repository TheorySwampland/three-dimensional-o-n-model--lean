module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Seed.FieldPrint

/-! One sampled station for the physical velocity on the curve, with all coefficients read in the original book. -/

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
    {γ : ℝ → Fin r → ℝ} (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0)
    {I : Type*} {l : Filter I} {t : I → ℝ} (ht : Tendsto t l (𝓝[≠] 0))
    (hstat : ∀ᶠ i in l, (fun j => g₀ j (γ (t i))) = 0)
    [l.NeBot] (hx : ∀ n, ChartPrint f.gain a.drift X n η x)
    {B : (Fin r → ℝ) → (Fin r → ℝ) →L[ℝ] Fin r → ℝ}
    (hB : Driven a.drift a.inverse (fun m => period_basis W w m f) B)
    {v₀ : ℝ → Fin r → ℝ} (hv : AnalyticAt ℝ v₀ 0)
    (hline : v₀ =ᶠ[𝓝 0] velocity B γ)

include hF hν hS hg hQ ha hs hr hc hl heq₀ hi hG hγ h₀ ht hstat hx hB hv hline

theorem observed_station (n : ℕ) :
    ∃ (φ : QuotientRing (Fin r) a.drift (n+1) →ₐ[ℝ] RealJet n)
        (ψ : QuotientRing (Fin r) a.drift (n+2) →ₐ[ℝ] RealJet (n+1))
        (b : Station p w W (Nat.le_succ n) φ ψ (periodRoom f hη) f.result.solution
          (f.gain.down ∘ x) (period_basis W w (n+1) f)),
      b.sheet.book = f.book ∧ b.Printed D X ∧ Sampled γ ψ ∧
      ∀ i, jet n (fun t => v₀ t i) =
        ((Letter.Period.Separated.along (Nat.le_succ n) φ).mapMatrix (period_basis W w (n+1) f) *ᵥ
          Insertion.velocity a ψ) i := by
  obtain ⟨φ,ψ,he,hψ,hV⟩ := pair hi hG a.experiment.zero hγ h₀ ht hstat n
  obtain ⟨b,hb,hP⟩ := station_above W w f hF.dual hF.words p hν hS hg hQ ha hs hr hc hl heq₀ hη
    (Nat.le_succ n) (hx (n+1)) φ ψ he
  refine ⟨φ,ψ,b,hb,hP,hψ,fun i => ?_⟩
  refine Eq.trans ?_ (congrFun (hV hB) i).symm
  refine jet_congr (analyticAt_pi_iff.mp hv i)
    (analyticAt_pi_iff.mp (analytic_velocity hB.analytic hγ h₀) i) ?_
  exact hline.mono fun τ h => congrFun h i

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Probe
end
