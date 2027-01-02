module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Drive

/-! Keep the two physical charts, their drivers and the registration on the
same stationary sample. The strong quotation can be increased after the
weak observation has been fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

namespace Coupling.Actual

open Filter Network Network.Flow Critical NonGaussian Stress MeasureTheory
open Network.Eliminate (low Label)
open Calibration.High (Supply)
open Calibration.High.Reprice (Transport)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Equator.Law (dimension)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Layout CutWidths)
open Chain.Lookup.Symmetry.Interval.Leg (MeasuredTrial)
open scoped Topology Classical

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable {ν : Collision.State} {S : LatticeFamily} {ψ : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [Nonempty κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : ψ ≠ 0}
    {hQ : Q ∈ clusterLaws ν S ψ} {hw : Equator.Rigid.Measured ν S ψ}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension ψ Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Chain.Scale.Cap.Physical.Layout hν S ψ (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : Chain.Scale.Cap.Physical.CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension ψ Q) 3)]
    (x : Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k)

local notation "Δ₀" => dimension ψ Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "β₀" => width (tri (L.a*k))
local notation "U₀" => (32 * (L.A * ((width (tri (L.a*k))):ℝ)))

open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)

variable {x} {a₀ : x.Session} {r₀ : a₀.Record} (z : r₀.Sheet)
    {n l j : ℕ} {P d u a b cost : ℝ} [FiniteDimensional ℝ (low Q (dimension ψ Q) P)]
    {e₁ : OrthonormalBasis (Fin n) ℝ (low Q (dimension ψ Q) P)}
    {q₁ : OrthonormalBasis (Fin l) ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal P)}
    {c₀ : Fin n → Label a b →₀ ℝ} {d₀ : Fin n → Mobius.Table.Outside →₀ ℝ}
    (t : Grade.Template (Spectrum.measured hν hS hp hw hQ) e₁ q₁ x.s.setup.orthonormalBasis
      a b L.A (width (tri (L.a*k))) j c₀ d₀ cost)
    {X : Supply (Fin n) Q (dimension ψ Q) 3 d u θ₁}
    (J : Transport t.result.valid t.result.bound t.gain X)
    {kit : Atlas.Column.Kit X.F u (dimension ψ Q) θ₁} (c : Atlas.Column.Selected X kit)

local notation "I₀" => (Fin x.s.rank → ℝ)
local notation "R₀" => MvPowerSeries (Fin x.s.rank) ℝ
local notation "small₀" =>
  𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => r₀.b i y) = 0)] 0


open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (period_basis)
open Acceleration.Start.Realization.Probe (Driven)

variable {t J c} (a₁ : Window t J c
      (𝓝[Set.ofPred (fun y : Fin x.s.rank → ℝ => (fun i => r₀.b i y) = 0)] 0) z.V.kernel z.V.exponent)

open Registration (Model)

structure Development (pair : Companion t d u θ₁ a₁.U) (M : Model t.frame) where
  spacing : Spacing
  record : Registered t c a₁.μ a₁.C a₁.U a₁.K a₁.ε M spacing
  priced : Priceable t a₁.μ M
  reserve : 2 + 16*t.frame.ratio.val ≤ M.radius
  narrow : 32^3*a₁.μ.val ≤ M.loss
  within : a₁.μ.val < ω.outer.val
  points : t.PointRows
  spacious : t.spacious
  D : Module.End R₀ (Fin n → R₀)
  Y : Flow.Family → R₀
  printed : FieldPrint t x.W D Y
  chart : ∀ i, FieldChart t J x.W D Y i a₁.μ a₁.x
  B : I₀ → I₀ →L[ℝ] I₀
  first : Driven x.s.coordinates.drift x.s.coordinates.inverse
    (fun i => period_basis x.W x.s.neutral i t) B
  X' : Supply (Fin n) Q Δ₀ 3 d u θ₁
  J' : Transport pair.strong.result.valid pair.strong.result.bound pair.strong.gain X'
  cost : M.cost ≤ X'.F.cost
  D' : Module.End R₀ (Fin n → R₀)
  Y' : Flow.Family → R₀
  printed' : FieldPrint pair.strong x.W D' Y'
  x' : I₀ → Table.Map pair.strong.frame.Tone
  chart' : ∀ i, FieldChart pair.strong J' x.W D' Y' i a₁.μ x'
  faithful : ∀ γ : ℝ → I₀, γ 0 = 0 → AnalyticAt ℝ γ 0 →
    Orbit.OnArc.{0} pair.strong J' z.V r₀.b a₁.μ (within.le.trans ω.small) x' γ
  B' : I₀ → I₀ →L[ℝ] I₀
  second : Driven x.s.coordinates.drift x.s.coordinates.inverse
    (fun i => period_basis x.W x.s.neutral i pair.strong) B'

theorem development (pair : Companion t d u θ₁ a₁.U)
    (hs : Flow.Room.Spacious L.first.frame L.first.tuning L.first.frame.bound)
    (ht : t.spacious) (hp₁ : t.PointRows) (hμ : a₁.μ.val < ω.outer.val)
    (hsmall : 32^3*a₁.μ.val ≤ a₁.ε) {D : Module.End R₀ (Fin n → R₀)}
    {Y : Flow.Family → R₀} (hF : FieldPrint t x.W D Y)
    (hc : ∀ i, FieldChart t J x.W D Y i a₁.μ a₁.x)
    {M : Model t.frame} {s : Spacing} (h : Registered t c a₁.μ a₁.C a₁.U a₁.K a₁.ε M s)
    (hp' : Priceable t a₁.μ M) (hr : 2 + 16*t.frame.ratio.val ≤ M.radius) (C₀ : ℝ) :
    ∃ g : Development z a₁ pair M, C₀ ≤ g.X'.F.cost := by
  obtain ⟨B,hB⟩ := weak_driver z a₁ hF hs ht hp₁ hμ
  obtain ⟨X',J',D',Y',h₁,hF',⟨x',hc',ho⟩,B',hB'⟩ :=
    strong_driver z a₁ hs pair hμ (max M.cost C₀)
  exact ⟨⟨s,h,hp',hr,hsmall.trans_eq h.loss.symm,hμ,hp₁,ht,D,Y,hF,hc,B,hB,
    X',J',(le_max_left ..).trans h₁,D',Y',hF',x',hc',ho,B',hB'⟩,(le_max_right ..).trans h₁⟩

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
