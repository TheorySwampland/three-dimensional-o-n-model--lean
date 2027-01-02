module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Term
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Timed.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Correction.Trial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Length
import Mathlib.Tactic.Ring

/-! Compare the measured and sampled arm on the very scene used for the terminal cut. The required depth is selected independently of the later physical rate. -/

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
local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v


open Reconcile
local notation "p₁" => Profile.sample (Radial.Magnetic.Word.Survey.sample x.v p₀.G 4) word₀
local notation "P₀" => Meet.Weight.threshold w₀ a.J'

open Relay.Clock (Fund Budget)

local notation "B₀" => width m₀^t.j
local notation "T₀" => Network.Flow.baseline t.T.frame.period t.T.result.valid.sound
  t.T.frame.cost_pos t.T.result.bound
local notation "L₁" => Reconcile.Endpoint.length t.T.frame

variable [DecidableEq κ]
    (d₀ : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)

set_option maxHeartbeats 7600000 in
set_option maxRecDepth 10000 in
theorem Sheet.Report.Observation.timed (hperiod : 8 < t.T.frame.period)
    (o M b : ℕ) (hb : 1 ≤ b) (H : ℝ) (hH : 1 ≤ H) :
    ∀ᶠ D₁ : ℕ in atTop, ∀ σ₁ ∈ Set.Ioo (0:ℝ) 1, ∀ A₂ ≥ 2*(L₁:ℝ)*H+3,
    ∀ᶠ s in g₀, let j := Meet.depth w₀ (D₁*b) s
      ∀ {D₀' : ℝ} {u : Fund ν t.T.book D₀' L.M L.C (3+6*L.δ) B₀}
        {N l d n₀ D P L₀ Lmin : ℕ} {c : Budget u.u o l 2 σ₁} {Z G β τ : ℝ}
        (y : Relay.Era.Scene (U := word₀) u c hν E t.T.frame L.R p₀.ρ p₀.α
          x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior x.v.U.letter (layers Z₀)
          (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose (a.inputs e.reading).baseline
          mark₀ (fun s j => Lag.charge d₀ e.reading.R s j) d N n₀ D P L₀ Lmin Z G β H A₂ τ (s,j)),
        2*Meet.depth w₀ b s ≤ y.n → ∀ v : Modes x.v, ‖v‖ ≤ 1 →
        ∀ r : Relay.Era.Certified (U := word₀) (s := s) u c hν y.context y.sensor E
          ((a.inputs e.reading).baseline s (-(j:ℤ))) mark₀ (fun s j => Lag.charge d₀ e.reading.R s j)
          v d D n₀ P (TreeJet.Transfer.ring hν).choose Z G β H A₂ τ (layers Z₀ s (-(j:ℤ)))
          (layers Z₀ s (-(j:ℤ)+1)) y.schedule.timely.1,
        Relay.Era.Delay.Timed t.T.result.solution ω.outer e.reading.R e.outer.raw w₀ b s o M v
          (y.context.system (TreeJet.table (U := word₀) ((a.inputs e.reading).baseline s (-(j:ℤ)))
            (Relay.Layout.domain m₀ j) v) r.f₁ r.g₁) ((B₀:ℕ):ℝ) y.n := by
  obtain ⟨E₁,hs⟩ := e.timed_precision e.cubic_view o b M
  have ht := e.outer.flat_drift x.s.coordinates.experiment.drift_zero
    x.s.coordinates.experiment.drift_flat
  have hu := e.outer.uniform_speed a.C.axis.speed a.nested.short e.next a.uniform
    (fun i => (a.cost_pos i).le) rfl ht
  have hf := Timed.finite (F := t.T.frame) (b := t.T.book) (m := m₀) (k := o)
    (U := word₀) (V := e.outer.raw) (R := e.reading.R) (p := p₁) (lab := mark₀)
    (K₀ := x.v.K) (B := B₀) (R₀ := L.R) (ρ := p₀.ρ) (u := ω.outer)
    t.T.result.valid.fit t.T.book_ends (t.T.placement (1/3) le_rfl) hperiod
    a.C.axis.speed a.nested.short hu (fun i => (Radial.Measured.positive a.cost_pos D₀ 1 i).le)
    e.reading.response.growth e.reading.response.zero (e.real_line o) (e.real_scale o)
    (fun _ _ _ _ hv => Cubic.perm x.witness.action hv) T₀ b E₁
  filter_upwards [(Relay.Era.Window.multiply hb).eventually hf,eventually_ge_atTop 1]
    with D₁ hd hD σ₁ hσ A₂ hA
  have hj := Whitney.Read.depth_top a.C.axis.speed (one_le_mul_of_one_le_of_one_le hD hb)
  have hp : (((L₁+L₁:ℕ):ℝ)*H+1+2) ≤ A₂ := by
    push_cast
    exact le_trans (le_of_eq (by ring)) hA
  filter_upwards [hs,hd,hj.eventually_ge_atTop (L₁+L₁),
    hj.eventually (Bundle.permits _ (zero_le_one.trans hH) hp)] with s hr he hl hx
  dsimp only
  intro D₀' u N l d n₀ D P L₀ Lmin c Z G β τ y hn v hv r
  exact r.timed t.T.book_ends t.T.result.valid.paid hσ hH hl hx hn hv hr
    (fun hm => he y.context _ v hv r.f₁ r.g₁ hm hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
