module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Packet.Column
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Chart.Select

/-! The single chosen dual realizes the low source, respects all exterior tests and transforms with the original letter action. -/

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

theorem Column.word_data :
    (∑ v, (signal).input 0 v = vacuum a.B.X.F a.B.u a.R.θ) ∧
      Flow.Mark.Orbit.project (colors (signal).mark ((signal).input 0)) =
        colors (signal).mark ((signal).input 0) := by
  have hh := Precision.Chart.Child.orbit c.branch
  rw [c.width_eq,c.op_eq] at hh
  exact hh

theorem Column.repairedWord_eq (R : Word Λ m₀ → low Q Δ₀ a.B.cutoff) (p : Word Λ m₀) :
    Precision.Visit.Same a.R.θ a.B.X.o a.B.X.h.fit.one (c.repairedWord R).small
      (toSlot r₂ ((c.repairedWord R).column p)) (toSlot r₂ (word₀ p)) := by
  obtain ⟨hi,hr⟩ := a.word_legs
  exact Repair.respects c.z a.Z.g c.S.grading a.half_spacing c.word_data.1 hi
    c.word_data.2 hr (a.clearance c) a.Z.slot (Nat.sub_pos_of_lt a.Z.late).ne' R p

theorem Column.repair_choice :
    ∃ R : Word Λ m₀ → low Q Δ₀ a.B.cutoff, Repair.Dual c.z.Y.probe R ∧
      ∀ d w, Turn.Paired a.R.θ d ((c.repairedWord R).column w)
        ((c.repairedWord R).column (Carrier.Spin.carryWord (bits x.ρ) d m₀ w)) := by
  obtain ⟨hi,hr⟩ := a.word_legs
  exact Repair.physical_selection c.z a.Z.g c.S.grading a.half_spacing c.word_data.1 hi
    c.word_data.2 hr (a.clearance c) a.Z.slot (Nat.sub_pos_of_lt a.Z.late).ne'
    sp₀ (bits x.ρ) c.equivariant c.strong

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
