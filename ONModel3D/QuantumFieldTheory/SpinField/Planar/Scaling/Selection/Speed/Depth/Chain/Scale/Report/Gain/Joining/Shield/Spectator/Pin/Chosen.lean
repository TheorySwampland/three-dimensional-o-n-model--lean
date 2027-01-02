module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Pin.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Clearance
import Mathlib.Tactic.Linarith

/-! Fix the actual branch at the high width. The packed and ordinary observations
both come from the printed chart of the same measured trial. -/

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
variable {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {q : Quote (Spectrum.measured hν hS hp hw hQ)}

variable {a : Paired x q M}

local notation "m₀" => tri (L.a*k)
local notation "Λ" => (A × Tag.Bits)
local notation "X₀" => a.R.supply
local notation "F₀" => a.R.supply.atWidth a.R.θ a.R.small

variable {s : x.Session} {t : s.Record} {z : t.Sheet} (v : Motion a z) (c : Column a)

include v in
set_option maxHeartbeats 2800000 in
theorem Motion.pin_acts :
    Shield.Spectator.Pin.Acts (m := m₀) a.B.X σ a.R.θ
      (c.U (Calibration.High.Supply.base F₀)) x.v.W := by
  have hd : 3 < a.B.d := by linarith only [a.B.height,Nat.cast_nonneg (α := ℝ) M]
  have hσ : Δ₀+2*σ ≤ 3 := by linarith only [x.gap,x.positive]
  have hj : 0 < a.Z.a+a.Z.n := (show 0 < 1025 by decide).trans_le
    (a.large.trans (a.first.trans (Nat.le_add_right _ _)))
  have hm : 1 < c.S.clearance := by rw [c.clearance_eq]; exact a.R.large
  have hr := a.R.represent Δ₀ (by simpa using x.positive.le)
  have hh := FieldPrint.pin_acts a.B.t a.B.J x.W v.printed hd a.R.gap hσ hj
    a.Z.depth.width_eq.symm a.R.step x.witness.action c.S c.width_eq a.R.less.le
    a.R.small c.op_eq c.mark_eq hm c.realized c.branch hr x.cell.covariant
    x.witness.approach x.gap a.R.loss a.R.positive a.B.invariant
  rw [c.op_eq] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
