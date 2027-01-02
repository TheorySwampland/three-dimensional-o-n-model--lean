module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Live.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Seed.Mark

/-! Run the measured-column window on the exact spin observation used for the final arm comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record

open Critical Filter MeasureTheory NonGaussian
open Equator.Law (dimension)
open Network
open Network.Flow (Spectrum Wide)
open Network.Eliminate (low)
open Letter.Packet.Field.Annulus.Symmetry (sector)
open Recovery.Letter
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Chain.Scale.Report.Gain.Ladder (tri)
open Chain.Scale.Cap.Physical (Layout Modes)
open Radial.Magnetic.Word
open scoped Topology Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {Q : FieldLaw 2}

variable {κ ι : Type} [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S} {hp : p ≠ 0}
    {hQ : Q ∈ clusterLaws ν S p} {hw : Equator.Rigid.Measured ν S p}
    [FiniteDimensional ℝ (low Q (dimension p Q) 44)]
    {E : OrthonormalBasis κ ℝ (low Q (dimension p Q) 44)}
    {q₀ : OrthonormalBasis ι ℝ (sector (Spectrum.measured hν hS hp hw hQ).system
      (Spectrum.measured hν hS hp hw hQ).orthogonal 44)}
    {L : Layout hν S p (Spectrum.measured hν hS hp hw hQ) E q₀}

open Chain.Scale.Cap.Physical (CutWidths)

variable {A : Type} [Fintype A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [Nonempty A] {k : ℕ} {σ : ℝ}
    {ω : CutWidths L.a σ} {θ₁ : Wide} {hθ : θ₁.val ≤ 1/10}

set_option maxHeartbeats 4200000
set_option maxRecDepth 7168
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 220000

variable [FiniteDimensional ℝ (low Q (dimension p Q) 3)]
    {x : MeasuredTrial (hS := hS) (hp := hp) (hQ := hQ) (hw := hw) L ω θ₁ hθ A k}
    {a : x.Session} {t : a.Record} {z : t.Sheet} {q : z.Report}

local notation "Δ₀" => dimension p Q
local notation "m₀" => tri (L.a*k)
local notation "s₀" => Real.log (width 1)
local notation "ℓ₀" => Real.log (width m₀)
local notation "g₀" => Chain.axis ν S p Q m₀ 1
local notation "Z₀" => Lookup.letters hν S x.h x.ψ x.ξ x.g m₀ ((width m₀:ℝ)^Δ₀) x.t x.D 1
local notation "D₀" => Selection.Layer.displacement x.s.coordinates.detector (Chain.Scale.Report.layers Z₀)
local notation "w₀" => Radial.Measured.cost D₀ (Speed.cost a.G a.β s₀ ℓ₀) 1

open Fold
attribute [local instance] Chain.Scale.Cap.Physical.Template.book_finite

variable [FiniteDimensional ℝ (Modes x.v)] {p₀ : t.Price} (e : q.Observation p₀)

local notation "word₀" => a.C.words a.J e.reading.R

open Recovery.Layer.Band.Tree (combine)
open Chain.Scale.Report (layers)
open Fold.Relay.Clock (Fund Budget)
open Fold.Relay.Epoch.Physical (Sample)
open Fold.Relay.Layout (Context)
local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "B₀" => width m₀^t.j
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v

theorem Sheet.Report.Observation.armed (o : ℕ) :
    ∃ D₁ ≥ (1:ℝ), ∃ u : Fund ν t.T.book D₁ L.M L.C (3+6*L.δ) B₀, ∃ Z ≥ (1:ℝ), ∃ G ≥ (1:ℝ),
    ∃ β > (0:ℝ), ∃ τ > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1, Z ≤ D₁ ∧ G ≤ D₁ ∧
    ∃ N ≥ 1, ∃ n₀ : ℕ,
    ∀ D ≥ TreeJet.Layout.budget m₀ N, ∀ l₀ : ℕ, ∀ σ₁ > (0:ℝ),
    ∀ (c : Budget u.u o l₀ 2 σ₁) (A₂ : ℝ) (P : ℕ), ∀ᶠ y : ℕ × ℕ in TreeJet.late g₀ N₀,
      ∃ l, ∃ V : Sensor (A × Tag.Bits) 0 l, ∃ W : Sensor (A × Tag.Bits) 0 (combine m₀ l),
      Sample (U := word₀) hν t.T.book E L.R B₀ L.M L.C (3+6*L.δ) n₀ L₀
        x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior x.v.U.letter (layers Z₀)
        (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose (a.inputs e.reading).baseline y V W ∧
      Relay.Relative.Resolution ν y.2 N n₀ (TreeJet.Transfer.ring hν).choose ∧
      G * ((y.2:ℝ)^(4*N+8))^(-β) ≤ u.η/2 ∧
      ∀ v : Modes x.v, ‖v‖ ≤ 1 →
        Relay.Epoch.Evidence x.v.K u.u D y.2 o σ₁ c.c A₂
          (TreeJet.table (U := word₀) ((a.inputs e.reading).baseline y.1 (-(y.2:ℤ))) (Relay.Layout.domain m₀ y.2) v) ∧
        ∀ {n : ℕ} {p : Site} {r : Spacing} {F : Flow.Frame κ} {δ : ℝ}
          (h : Context x.v.K N y.2 B₀ n p L.R p₀.ρ F t.T.book δ r) (hp : ‖p‖ ≤ width m₀),
        (y.2:ℝ)^(4*N+8) ≤ r.val → (Relay.Layout.level F.ratio r n).val ≤ (width m₀:ℝ)^y.2 →
        Relay.Live.Chosen (Relay.Live.half u) hν h hp V
          (TreeJet.table (U := word₀) ((a.inputs e.reading).baseline y.1 (-(y.2:ℤ)))
          (Relay.Layout.domain m₀ y.2) v) mark₀ word₀ y.1 v o P Z G β σ₁ H A₂ τ
          ((layers Z₀) y.1 (-(y.2:ℤ))) ((layers Z₀) y.1 (-(y.2:ℤ)+1)) := by
  obtain ⟨_,_,_,_,hg,_⟩ := id x.correct
  have hm : 1 < width m₀ := Nat.one_lt_cast.mp (t.T.frame.period_gt.trans_eq t.T.period)
  have hB := one_lt_pow₀ hm t.depth.ne'
  have hh : 3 < 3 + 6 * L.δ := lt_add_of_pos_right _ (mul_pos (by norm_num) L.positive.1)
  exact Relay.Live.window (Λ := Q) (d := 44) (A := A) (m := m₀)
    (l := g₀) (T := N₀) (q := layers Z₀) (U := word₀)
    hν x.correct (inv_pos.mpr x.entry_pos) hm x.v.interior hg (a.inputs e.reading) x.marked
    t.T.book E L.R L.mass L.cost hB hh o p₀.ρ (t.sampled e.reading)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
