module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Domain

/-! Every fixed derivative of one actual exterior insertion has an exponentially small integral on the moving sparse windows of the calibrated trial. -/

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

open Letter.Period.Magnetic.Insertion (density velocity)
open Selection.Return.Local.Response (lower)
open Acceleration.Start.Realization (top)
variable {G : Flow.Frame κ} (hcost : f.gain.a * f.frame.cost ≤ G.cost)
    (hperiod : G.period = f.frame.period) (hlong : G.long = f.frame.long)
    (d₁ : Matrix κ κ (Jet ℂ n))

local notation "Φ" => Selection.Return.Local.Pair.jetRead a (M+1) (Selection.Return.Local.Response.lower a (M+1) ψ)
local notation "F₁" => W.read (M+1) Φ
local notation "K₁" => density p w W ψ (velocity a ψ)
local notation "I₁" => Insertion.Chain.field b.sheet.book F₁ b.sheet.dual d₁ (Insertion.Chain.pulse K₁) f.frame

include hcost hperiod hlong

open Network.Volume (Space)
open Acceleration.Support (Fiber)
open Acceleration.Start.Local (region)
open QFTInfra.Foundation (Point)
open Real (exp log)
open MeasureTheory

theorem sparse_integral (hprotect : G.protect = f.frame.protect)
    {r₀ : ℝ} (hpos : 0 < r₀) (hsmall : r₀/2 ≤ 1)
    {θ : Flow.Wide} (hθ : 0 < θ.val) (P₀ : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ j₀ : ℕ, 8*j₀ ≤ N →
      ∀ R ⊆ Translation.window j₀, R.card ≤ P₀ →
      ∀ X₀ : Finset Site, Translation.window N ⊆ X₀ → ∀ v : Fiber G (r₀/2) r₀ R,
      ∀ f₀ : Space → ℝ, (∀ y₀, ‖f₀ y₀‖ ≤ ‖top n (I₁ v.val (WithLp.ofLp y₀))‖) →
        Acceleration.Start.Transfer.amount f.gain.a v.val * ‖∫ y₀ in (region r₀ X₀)ᶜ, f₀ y₀‖ ≤
          B * exp (-log 2 * N) * Flow.Slot.price G θ.val v.val := by
  obtain ⟨μ,hμ,hu,hθ',hlight⟩ := light_width G P₀ hθ
  have hv := narrow_decay hν hS hg hQ ha hs hr hc hl heq₀ hΔ hi b hb hB hF hcost
    hperiod hlong d₁ hμ hu (top n)
  have hf := (show (2:ℝ) ≤ 4096 by norm_num).trans h.fit.protect
  obtain ⟨B,hB,hI⟩ := hv.dyadic f.gain.one hf hperiod hlong hprotect hpos hsmall hθ'
  refine ⟨B,hB,?_⟩
  filter_upwards [hI] with N hN k hk R hR hcard
  exact hN k hk R hR ((mul_le_mul_of_nonneg_left (gapCost_mono G hcard) μ.nonneg).trans hlight)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
