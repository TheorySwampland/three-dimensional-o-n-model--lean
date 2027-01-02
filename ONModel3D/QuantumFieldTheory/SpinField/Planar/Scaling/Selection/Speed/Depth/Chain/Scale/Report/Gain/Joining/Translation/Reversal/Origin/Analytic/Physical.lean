module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Selected
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Analytic.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Realization.Response.Aligned
import Mathlib.Tactic.NormNum

/-! The omitted integral admits one geometric estimate before any direction, support, or order is chosen. Only the overall constant and minimum radius depend on the support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired

open Critical Filter MeasureTheory NonGaussian Stress Reference
open Meet.Restart.Tagged (reader)
open Recovery.Letter Recovery.Layer.Match
open Recovery.Letter.Restart.Symmetry (bits)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Letter.Packet.Field (rebase Model)
open Chain.Scale.Report.Gain.Ladder (tri width_tri)
open Chain.Scale.Cap.Physical (Stationary Layout CutWidths)
open Equator.Law (dimension)
open Network.Eliminate (low)
open Network.Flow (Spectrum Wide)
open Selection.Letter.Packet.Field.Annulus.Symmetry (sector fixedEigen)
open Chain.Scale.Report.Gain.Joining
open Chain.Scale.Report.Gain.Joining.Precision.Seed.Bare.Rooted (Anchored FieldFamily)
open Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Orbit
  (Quote Display Register Block outerProtection)
open scoped Classical Topology

set_option maxHeartbeats 2200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 250000
open Network
open Precision.Seed.Bare.Rooted (FieldPrint FieldChart)
open Calibration.Parent.Seed
open Chain.Scale.Cap.Physical (Modes)
open Network.Flow.Slot (Mass scale)
open Letter.Period.Magnetic.Report (Step)
open Meet.Terminal (rule)
open Precision.Seed.Bare.Rooted (Prepared Priced)
open UniqueCFT.Report (Law)
open Acceleration
open Chain.Scale.Report.Gain

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}
    {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}
    {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k M k₀ : ℕ} {σ C₀ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}
    [FiniteDimensional ℝ (low Q (dimension p Q) 3)]

local notation "Δ₀" => dimension p Q
local notation "sp₀" => Spectrum.measured hν hS hp hw hQ
local notation "trial" => MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A
local notation "base₀" => BaseTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ A

variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

variable {a : Paired x q M}

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => a.R.supply
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small
local notation "op₀" => Calibration.High.Supply.replacement (F₀) a.R.gap sp₀ a.R.k
local notation "π₀" => Letter.Period.Magnetic.Initial.Orbit.project (bits x.ρ)
local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "Y₀" => π₀ (a.R.Y Δ₀)
local notation "Z₀" => Letter.Period.Magnetic.Recovery.Local.Start.initial (Calibration.High.Supply.h F₀) a.B.X.c a.R.a₀ Δ₀
local notation "A₀" => (‖a.R.supply.m.lift a.Z.n‖ + 1)
local notation "R₀" => (((Stress.Fixed.Construction.Mesh.Root.Block.width m₀:ℝ)^M)⁻¹)
local notation "size₀" => ((Fintype.card Λ:ℝ) * (a.Z.T+1))
local notation "J₀" => a.B.J.atWidth a.B.t.result.solution.steady a.R.μ (a.R.less.le.trans a.R.small)

local notation "law₀" => Carrier.Spin.uniform Λ

open Network.Flow (Family)
open Shield.Spectator.Family (along_zero along_analytic)
open Precision.Seed.Bare.Rooted (paired_widths)
open Start.Realization.Probe (vector velocity)
open Start.Transfer.RealArc (Rates)
open Shield.Frontier.Letter.Activation.Route.Trace.Component.Address (balancedRoot)
open Experiment (Direction)
open QFTInfra.Foundation

variable {c : Column a} {pad : A × Tag.Bits} {k₁ q₁ q₂ : ℝ}
    {u : Tariff c pad k₁ q₁ q₂}
    {s : x.Session} {t : s.Record} {z : t.Sheet} {v : Motion a z}
    {ι' : Type} [Fintype ι'] {π : (ι' → ℝ) → Modes x.v} (d : Insertion u v π)

local notation "dc" => x.s.setup.orthonormalBasis.toBasis.equivFunL.toContinuousLinearMap
local notation "Γ" => dc ∘ π
local notation "φ₀" => fun b : Modes x.v => fun j => t.b j (dc b)
local notation "V₁" => Direction φ₀ π
local notation "γ₀" => fun i : V₁ => fun τ : ℝ => Γ (τ • i.val)
local notation "y₀" => v.f ∘ Γ
local notation "v₀" => fun i : V₁ => fun τ : ℝ => Acceleration.Start.Realization.Probe.vector v.B Γ (τ • i.val) i.val
local notation "N₀" => a.strongTuning
local notation "u₀" => r₂*(1/2+a.R.δ)
local notation "u₁" => r₂*(1/2+Live.aperture m₀ (max a.B.u x.v.a) a.R.δ)
local notation "v₂" => r₂*Precision.Chart.Child.inside m₀ (max a.B.u x.v.a)
local notation "curve" => a.B.J.move ∘ y₀

open Letter.Period.Magnetic.Insertion.Physical (Station)
open Letter.Period.Magnetic.Axis.Mixed (Laws arc_laws)
open Chain.Scale.Cap.Physical (period_basis)
open UniqueCFT.Rigidity.Arc (RealJet QuotientRing)
open Selection.Return.Local (Level Projection resolution)
open Start.Realization.Probe (periodRoom Sampled jet analytic_velocity observed_station)
open scoped Matrix

local notation "Z₀₁" => x.s.coordinates.drift
local notation "room₁" => periodRoom a.B.t (a.R.less.le.trans a.R.small)
local notation "basis₁" => fun n => period_basis x.W x.s.neutral n a.B.t

open Start.Realization
open Shield.Spectator.Family (Across)
open Shield.Frontier.Letter.Activation.Record.Exterior.Response (Majorant omitted)
open Joining.Translation.Interior.Exterior (ratios margin margin_pos)
local notation "T₃" => a.B.t
local notation "E₁" => fun i : V₁ => And.left
  (paired_widths a.B.t J₀ a.R.less a.R.small (along_zero d.base i.val) (along_analytic d.analytic i.val))
local notation "U₂" => Estimate.Uniform a.B.t.gain a.R.μ v.f a.B.t.result.solution
  (γ₀) (v₀) a.B.X.F (Flow.Slot.Room.fit (room₁))
local notation "δ₁" => fun i : V₁ => i.val

set_option maxHeartbeats 4200000
set_option maxRecDepth 6144
set_option synthInstance.maxSize 1024

include d in
set_option maxHeartbeats 2300000 in
theorem Insertion.response_rate (hπ : AnalyticAt ℝ π 0) (hz : π 0 = 0) :
    ∃ C ≥ (1:ℝ), ∀ {u' : ℝ}, u' ≤ 1 → ∀ a₁ : Wide, a.R.μ.val ≤ a₁.val →
      ∃ L B H : ℝ, 0 < L ∧ 0 ≤ B ∧ 1 ≤ H ∧
      ∀ (m : ℕ) (X : Finset Site), X ⊆ box m → ∀ i : V₁, ∃ f : ℕ → Flow.Family → Network.Volume.Space → ℝ,
        (∀ n, Majorant a.B.X.F u' r₂ X a₁ a.B.t.gain.a
          (L*(2*(m:ℝ)+1)) (B*H^(box m).card*C^n) (f n)) ∧
        (∀ n, Shield.Frontier.Letter.Activation.Record.Exterior.Response.omitted (e := E₁ i) (S := a.B.t.result.solution) (v := v₀ i) (u := u₀)
          (r := r₂) (b := d.B₂) (a := a₁) n (f n)) := by
  obtain ⟨Y⟩ := d.exterior_budget hπ hz
  have hC := Y.hK.trans (le_max_left Y.K (2*Y.C*Y.H))
  refine ⟨Estimate.growth Y.K Y.C Y.H,hC,fun {u'} hu a₁ hw => ?_⟩
  have hf : 2 ≤ a.B.t.frame.protect :=
    (by norm_num : (2:ℝ) ≤ 4096).trans (room₁).fit.protect
  obtain ⟨L,B,H,hL,hB,hH,hbound⟩ := Estimate.support_bound hf a.B.J.period a.B.J.long
    a.B.J.protect hu hw (margin_pos a.B.t.frame N₀ Y.R) (zero_le_one.trans hC)
    (Estimate.coefficientCost_nonneg a.B.t.frame a.B.X.F N₀ a.R.μ Y.R Y.hB (zero_le_one.trans Y.hC) Y.hA)
    N₀ a.B.t.gain.a r₂
  obtain ⟨l,p₀,ho⟩ := d.stations
  refine ⟨L,B,H,hL,hB,hH,fun m X hX i => ?_⟩
  obtain ⟨h₀,hγ,_,_,_⟩ := d.along i
  have he (n : ℕ) : ∃ f : Flow.Family → Network.Volume.Space → ℝ,
      Majorant a.B.X.F u' r₂ X a₁ a.B.t.gain.a
        (L*(2*(m:ℝ)+1)) (B*H^(box m).card*Estimate.growth Y.K Y.C Y.H^n) f ∧
      Shield.Frontier.Letter.Activation.Record.Exterior.Response.omitted (e := E₁ i) (S := a.B.t.result.solution) (v := v₀ i) (u := u₀)
        (r := r₂) (b := d.B₂) (a := a₁) n f := by
    obtain ⟨φ,ψ,b,_,hP,hψ,ht,hLaw⟩ := ho i n
    exact Estimate.selected a.B.t.gain b (γ₀) (v₀) i hγ h₀ hψ (E₁ i) a.B.J.protect
      (d.velocity_analytic i) ht d.room d.setup d.bulk hP (fun j => (v.finite j).1.weak)
      x.cubic hLaw (sp₀).small hν hS hp hQ Y (hbound m X hX n)
  exact ⟨fun n => (he n).choose,fun n => (he n).choose_spec.1,fun n => (he n).choose_spec.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
