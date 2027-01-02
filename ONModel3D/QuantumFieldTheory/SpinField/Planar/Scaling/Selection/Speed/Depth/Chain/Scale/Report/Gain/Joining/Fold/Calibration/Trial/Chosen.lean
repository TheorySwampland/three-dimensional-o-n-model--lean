module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Calibration.Trial.Witness
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Drive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Funding.Clearance
import Mathlib.Tactic.Linarith

/-! Read the finite rectangular chart on the chosen charged signal using the high witness at zero. -/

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
local notation "K₃" => ((Fintype.card Λ:ℝ) * (a.Z.T+1))
local notation "J₀" => a.B.J.atWidth a.B.t.result.solution.steady a.R.μ (a.R.less.le.trans a.R.small)


open Precision.Seed.Bare.Rooted (Witness)
open Translation.Placement (Outer install)
open Equator.Rigid (normalizedLaw)
open Experiment.Reading (groupedReader)
open Acceleration.Support (Space)

variable {s : x.Session} {t : s.Record} {z : t.Sheet} (v : Motion a z) (c : Column a)

local notation "in₀" => c.U (Calibration.High.Supply.base F₀)
local notation "word₀" => Precision.Chart.Child.word a.R.ℓ c.S.grading
  a.B.X.h.upper a.B.X.h.fit.one a.R.θ in₀
local notation "start₀" => fun i => Precision.Seed.Shrink.push a.R.ℓ a.Z.g.small
  a.Z.g.protect a.R.θ (in₀ i)
local notation "signal" => Menu.fixed op₀ Tag.mark a.R.gap.positive x.margin_pos
  (one_pos.trans_le a.Z.one) in₀ c.limited c.margin
local notation "room₀" => Calibration.High.Supply.h (F₀)
local notation "K₀" => Meet.Terminal.rule x.v.interior 0

theorem half_spacing (a : Paired x q M) :
    (scale a.B.X.F a.R.ℓ).val/2 < 1/2 := by
  have hℓ : 0 < a.R.ℓ := (show 0 < 1025 by decide).trans_le (a.large.trans a.horizon)
  rw [Flow.Slot.scale_val]
  exact div_lt_div_of_pos_right
    (inv_lt_one_of_one_lt₀ (one_lt_pow₀ a.B.X.large hℓ.ne')) zero_lt_two

theorem tag_width (a : Paired x q M) : 2 ≤ (Stress.Fixed.Construction.Mesh.Root.Block.width (tri (L.a*k)):ℝ) := by
  have h : 8 ≤ tri (L.a*k) := a.grid
  exact_mod_cast (show 2 ≤ Stress.Fixed.Construction.Mesh.Root.Block.width (tri (L.a*k)) by unfold Stress.Fixed.Construction.Mesh.Root.Block.width; omega)

theorem tag_loss (a : Paired x q M) :
    Letter.Period.Magnetic.Placement.loss a.B.X.F a.R.μ.val ≤ 1 := by
  have h : σ ≤ 1 := by linarith only [x.gap,(sp₀).positive]
  have h' := a.R.loss
  unfold Letter.Period.Magnetic.Placement.loss at h' ⊢
  rw [a.R.half,div_mul_eq_mul_div]
  linarith only [h',h]

theorem relative_value (a : Paired x q M) (y : Table.Map a.B.X.F.Tone) :
    Flow.value a.B.X.F.cost a.B.X.F.period_pos
      (a.B.X.F.put a.B.X.o a.R.μ.width y) a.R.μ.width =
    Flow.value a.B.X.F.cost a.B.X.F.period_pos
      (a.B.X.F.put a.B.X.o a.R.θ.width (a.B.X.F.widen a.R.μ.val a.R.θ.val y)) a.R.θ.width :=
  a.B.X.F.value_put a.B.X.stable a.R.μ a.R.θ a.R.less.le y

include v in
set_option maxHeartbeats 2800000 in
theorem Motion.witness {R n : ℕ} (T : Translation.Tilt (Word Λ m₀))
    (o : Outer (normalizedLaw Q) (groupedReader x.v.W Δ₀ m₀) n R T.zone)
    (hz : T.zone ⊆ box R)
    (he : T.base = (install o).draw (normalizedLaw Q)) (τ : ℝ) :
    ∃ O : ContinuousMultilinearMap ℝ (fun _ : ↥(box R) => Space a.B.X.F (r₂/2) r₂ {0}) ℝ,
      Precision.Probe.Direct a.R.θ a.B.X.h.fit.one a.B.X.o a.R.ℓ a.half_spacing R O ∧
      Precision.Seed.Bare.Rooted.Witness (s := signal) (h := room₀) (j := a.Z.j)
        (i := a.Z.i) (b := 0) (k := a.Z.a+a.Z.n+a.R.ℓ-a.Z.i) X₀ K₀ word₀ O start₀ T τ := by
  have hd : 3 < a.B.d := by linarith only [a.B.height, Nat.cast_nonneg (α := ℝ) M]
  have hσ : Δ₀+2*σ ≤ 3 := by linarith only [x.gap,x.positive]
  have hj : 0 < a.Z.a+a.Z.n :=
    (show 0 < 1025 by decide).trans_le
      (a.large.trans (a.first.trans (Nat.le_add_right _ _)))
  have hm : 1 < c.S.clearance := by rw [c.clearance_eq]; exact a.R.large
  have hr := a.R.represent Δ₀ (by simpa using x.positive.le)
  have hW : (signal).input 0 = c.U c.S.op.base := by rw [c.op_eq]; rfl
  exact FieldPrint.at_width (p₁ := o) a.B.t a.B.J x.W v.printed hd a.R.gap hσ hj
    a.Z.depth.width_eq.symm a.R.step x.witness.action c.S c.width_eq a.R.less.le
    a.R.small c.op_eq c.mark_eq hm c.realized c.branch hr x.cell.covariant
    x.witness.approach x.gap a.R.loss a.R.positive c.z a.B.invariant c.op_eq.symm
    c.mark_eq hW hz he τ a.half_spacing (a.clearance c) a.Z.slot
    (Nat.sub_pos_of_lt a.Z.late).ne'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Paired
end
