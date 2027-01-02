module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Sparse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Station
import Mathlib.Tactic.Positivity

/-! The actual finite motor and the derivative of the uncut chart have exponentially close coefficients on every fixed-cardinality moving window. -/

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

open Acceleration.Start
open Acceleration.Start.Realization
open Acceleration.Support (Fiber)
open Shield.Frontier.Letter.Activation.Record.Arc (coeff)
open Letter.Period.Magnetic.Insertion (velocity)
open Real (exp log)

variable {γ : ℝ → Fin r → ℝ}
    (hγ : AnalyticAt ℝ γ 0) (h₀ : γ 0 = 0) (hψ : Probe.Sampled γ ψ)
    {G : Flow.Frame κ} {o₁ : G.Tables} {y₁ : ℝ → Table.Map G.Tone}
    (e₁ : Acceleration.Start.Local.Repricing f.frame G f.gain.a η f.result.table o₁ (x ∘ γ) y₁)
    (hcost : f.gain.a * f.frame.cost ≤ G.cost) (hprotect : G.protect = f.frame.protect)
    {v₀ : ℝ → Fin r → ℝ} (hv : AnalyticAt ℝ v₀ 0)
    (hz : ∀ i, Probe.jet n (fun t => v₀ t i) =
      ((Letter.Period.Separated.along hn φ).mapMatrix Y *ᵥ velocity a ψ) i)
    {K u₀ r₀ b₁ : ℝ} (hA : Flow.Room.Ample G {f.tuning with normal := f.result.normal, vacuum := f.result.vacuum} K)
    (hS₁ : Acceleration.Start.Contact.Setup G {f.tuning with normal := f.result.normal, vacuum := f.result.vacuum} u₀)
    (hsize : Transfer.Bulk.Size G u₀ r₀ b₁)
    (hx : ∀ z : Flow.Family, Flow.Room.Proper f.frame z →
      Flow.Grade.Realizes a.drift (X z) (Flow.Mark.datum f.result.table η x z))

variable [Nonempty κ]

local notation "R₀" => Acceleration.Start.Contact.raw f.frame f.result.table η (x ∘ γ)
local notation "A₀" => Seam.Full.response e₁ f.result.solution v₀ b₁ Set.univ
include hγ h₀ hψ e₁ hcost hprotect hv hz hA hS₁ hsize hx

theorem response_bound (hpos : 0 < r₀) (hsmall : r₀/2 ≤ 1)
    {θ : Flow.Wide} (hθ : 0 < θ.val) (P₀ : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ N : ℕ in atTop, ∀ j₀ : ℕ, 8*j₀ ≤ N →
      ∀ R ⊆ Translation.window j₀, R.card ≤ P₀ →
      ∀ X₀ : Finset Site, Translation.window N ⊆ X₀ → ∀ v : Fiber G (r₀/2) r₀ R,
      ∀ hv₁ : Acceleration.Support.Carrier G u₀ r₀ X₀ v.val, ∀ a₁ : Flow.Wide,
        Acceleration.Start.Transfer.amount f.gain.a v.val *
          |Shield.Frontier.Letter.Activation.Record.Arc.coeff 0 (fun τ => A₀ τ a₁ (⟨v.val,hv₁⟩ : Fiber G u₀ r₀ X₀) (fun _ => R₀ τ)) n -
            ((n+1:ℕ):ℝ) * Shield.Frontier.Letter.Activation.Record.Arc.coeff 0 (fun τ => R₀ τ v.val) (n+1)| ≤
          B * exp (-log 2 * N) * Flow.Slot.price G θ.val v.val := by
  obtain ⟨B,hB₁,hI⟩ := sparse_integral hν hS hg hQ ha hs hr hc hl heq₀ hΔ hi b hb hB hF
    hcost e₁.period e₁.long 0 hprotect hpos hsmall hθ P₀
  refine ⟨B,hB₁,?_⟩
  filter_upwards [hI] with N hN k hk R hR hcard X₀ hX v hv₁ a₁
  have he := Response.actual b hγ h₀ hψ e₁ hprotect hv hz hA hS₁ hsize hB hx hΔ hν hS hg hQ
    a₁ (⟨v.val,hv₁⟩ : Fiber G u₀ r₀ X₀)
  rw [he,abs_neg,← Real.norm_eq_abs]
  refine hN k hk R hR hcard X₀ hX v _ fun y₀ => ?_
  rw [Response.masked,Set.indicator_apply]
  split
  · exact le_rfl
  rw [norm_zero]
  exact norm_nonneg _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
