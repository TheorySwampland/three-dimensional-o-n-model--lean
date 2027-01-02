module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Development
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Cost
import Mathlib.Tactic.Linarith

/-! The measured strong frame has the original period, endpoints and
mark multiplier. Its protection covers the entire old registration. -/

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
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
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

variable {z a₁} {pair : Companion t d u θ₁ a₁.U} {M : Model t.frame}
    (g : Development z a₁ pair M)

open Shield.Frontier.Letter.Activation.Route.Trace

theorem Development.period : g.X'.F.period = t.frame.period :=
  g.J'.period.trans (pair.strong.period.trans t.period.symm)

theorem Development.long : g.X'.F.long = t.frame.long :=
  g.J'.long.trans (pair.strong.long.trans t.long.symm)

theorem Development.ratio : g.X'.F.ratio.val = t.frame.ratio.val := by
  change g.X'.F.period^g.X'.F.long = t.frame.period^t.frame.long
  rw [g.period,g.long]

theorem Development.ends : g.X'.F.ends = t.frame.ends := g.J'.ends.trans pair.ends

theorem Development.price : g.X'.m.a = t.gain.a := g.J'.price.trans pair.gain

theorem Development.protect : g.X'.F.protect = 64*M.guard*t.frame.period :=
  g.J'.protect.trans (pair.amount g.record.guard)

theorem Development.guard : 2*M.guard ≤ g.X'.F.protect := by
  rw [g.protect]
  have h := le_mul_of_one_le_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (zero_le_one.trans M.guard_pos)) t.frame.period_gt.le
  linarith only [h,M.guard_pos]

theorem Development.budget {D : ℝ} {n₀ j₀ : ℕ} (p : ChartMesh M D n₀ j₀)
    {η θ : Wide} (ha : η.val ≤ 2*M.loss) (hb : θ₁.val ≤ θ.val) :
    Chart.Budget M g.X'.F n₀ (Slot.scale t.frame j₀) η θ g.X'.m.a := by
  rw [g.price]
  exact p.budget g.period g.long g.record.marked g.cost g.narrow ha
    (by rw [g.record.loss]; exact a₁.doubled.trans hb)

theorem Development.rooms (r : ℝ) (X₀ : Finset Site) :
    ∀ᶠ n₀ : ℕ in atTop, ∃ j₀, ChartMesh M 16 n₀ j₀ ∧
      ∀ u ≤ (1:ℝ), ∀ V ⊆ X₀, Chart.Room M g.X'.F u r V n₀ (Slot.scale t.frame j₀) :=
  Coupling.Actual.rooms le_rfl g.reserve g.period g.long g.guard r X₀

end Coupling.Actual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
