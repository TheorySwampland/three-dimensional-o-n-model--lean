module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Chosen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Restrict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Respect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Zoom.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Parent.Seed.Live.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Orbit
import Mathlib.Tactic.Linarith

/-! Keep the actual probe correction on the private insertion width, and lower this same column for the signed trial. -/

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

set_option maxHeartbeats 3800000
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

variable (c : Column a)

local notation "op₀" => Calibration.High.Supply.replacement (F₀) a.R.gap sp₀ a.R.k
local notation "r₂" => Subtype.val (scale a.B.X.F a.R.ℓ)
local notation "u₁" => r₂*(1/2+Live.aperture m₀ (max a.B.u x.v.a) a.R.δ)
local notation "in₀" => c.U (Calibration.High.Supply.base F₀)
local notation "word₀" => Precision.Chart.Child.word a.R.ℓ c.S.grading
  a.B.X.h.upper a.B.X.h.fit.one a.R.θ (in₀)
local notation "signal" => Menu.fixed op₀ Tag.mark a.R.gap.positive x.margin_pos
  (one_pos.trans_le a.Z.one) in₀ c.limited c.margin
local notation "room₀" => Calibration.High.Supply.h (F₀)

open Translation.Reversal.Direct
open Shield.Zoom (Columns)
open Support (toSlot)
open Start (drop)
open Letter.Period.Magnetic.Report (vacuum colors)
open Letter.Period.Magnetic.Initial.Place (Invariant Substitute)
open scoped NNReal

def Column.repairedWord (R : Word Λ m₀ → low Q Δ₀ a.B.cutoff) :
    Columns (Word Λ m₀) a.B.X.F u₁ r₂ a.R.θ :=
  let columns := Repair.columns c.z a.Z.g word₀ R
  Repair.restrict columns
    (Live.radii m₀ a.R.length x.v.actual.narrow).2.2.2.1.le

def Column.lowerWord (R : Word Λ m₀ → low Q Δ₀ a.B.cutoff)
    {θ : Wide} (hχ : θ.val ≤ a.R.θ.val) :
    Columns (Word Λ m₀) a.B.X.F u₁ r₂ θ :=
  ⟨(c.repairedWord R).pos,(c.repairedWord R).lower,(c.repairedWord R).small,
    (c.repairedWord R).protect,fun w => drop a.B.X.F (r₂/2) r₂ {0} hχ
      ((c.repairedWord R).column w)⟩

theorem Column.lowerWord_eq (R : Word Λ m₀ → low Q Δ₀ a.B.cutoff)
    {θ : Wide} (hχ : θ.val ≤ a.R.θ.val) (p : Word Λ m₀) :
    (c.lowerWord R hχ).column p =
      drop a.B.X.F (r₂/2) r₂ {0} hχ ((c.repairedWord R).column p) := rfl

variable (a) in
theorem word_legs :
    Invariant a.B.X.F (Flow.value a.B.X.F.cost a.B.X.F.period_pos a.B.X.o a.R.θ.width) ∧
      Substitute room₀ a.B.X.o op₀ := by
  have hd : 3 ≤ a.B.d := by linarith only [a.B.height,Nat.cast_nonneg (α := ℝ) M]
  have hσ : Δ₀+2*σ ≤ 3 := by linarith only [x.gap,x.positive]
  have hj : 0 < a.Z.a+a.Z.n := (show 0 < 1025 by decide).trans_le
    (a.large.trans (a.first.trans (Nat.le_add_right _ _)))
  exact Calibration.High.Supply.measured_legs F₀ hd a.R.gap hσ x.W sp₀ a.B.ends a.B.invariant
    hj (a.Z.depth.width_eq.symm.trans (pow_one _).symm) a.R.step

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
