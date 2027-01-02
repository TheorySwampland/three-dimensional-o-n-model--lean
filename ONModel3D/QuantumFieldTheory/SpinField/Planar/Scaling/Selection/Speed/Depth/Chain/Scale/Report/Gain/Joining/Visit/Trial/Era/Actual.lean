module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Armed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Refined
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Window

/-! Fix the geometric decay on the original observation before choosing the exponential loss, the stopping power, and the required moment and sensor depth. -/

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

open Chain.Scale.Report (layers)
open Fold.Relay.Clock (Fund Budget)
local notation "N₀" => Meet.Weight.actual w₀ a.J'
local notation "B₀" => width m₀^t.j
local notation "mark₀" => Radial.Magnetic.Word.Seed.mark x.v

variable [DecidableEq κ]
    (d₀ : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)

theorem Sheet.Report.Observation.era (o : ℕ) :
    ∃ D₁ ≥ (1:ℝ), ∃ u : Fund ν t.T.book D₁ L.M L.C (3+6*L.δ) B₀,
    0 < ((B₀:ℕ):ℝ)^3*u.a.r ∧ ((B₀:ℕ):ℝ)^3*u.a.r < 1 ∧
    ∃ Z ≥ (1:ℝ), ∃ G ≥ (1:ℝ), ∃ β > (0:ℝ), ∃ τ > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1,
      Z ≤ D₁ ∧ G ≤ D₁ ∧ ∃ N ≥ 1, ∃ n₀ : ℕ,
    ∀ σ₁ ∈ Set.Ioo (0:ℝ) 1, ∃ d ≥ 4*N+8,
    ∀ D ≥ TreeJet.Layout.budget m₀ N, ∀ l ≥ 2, ∀ c : Budget u.u o l 2 σ₁,
    ∀ A₂ ≥ Relay.Record.request u m₀ σ₁ H, ∀ P Lmin : ℕ,
    ∀ᶠ y : ℕ × ℕ in TreeJet.late g₀ N₀,
      Nonempty (Relay.Era.Scene (U := word₀) u c hν E t.T.frame L.R p₀.ρ p₀.α
        x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior x.v.U.letter (layers Z₀)
        (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose (a.inputs e.reading).baseline
        mark₀ (fun s j => Lag.charge d₀ e.reading.R s j) d N n₀ D P L₀ Lmin Z G β H A₂ τ y) := by
  obtain ⟨D₁,hD₁,u,Z,hZ,G,hG,β,hβ,τ,hτ,H,hH,L₀,hL₀,hz,hg,N,hN,n₀,hw⟩ := e.armed o
  have hm : 1 < width m₀ := Nat.one_lt_cast.mp (t.T.frame.period_gt.trans_eq t.T.period)
  have hB : 1 < B₀ := one_lt_pow₀ hm t.depth.ne'
  have hp₀ : 0 < ((B₀:ℕ):ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans hB)
  refine ⟨D₁,hD₁,u,mul_pos (pow_pos hp₀ _) u.a.pos,u.decay,Z,hZ,G,hG,β,hβ,τ,hτ,
    H,hH,L₀,hL₀,hz,hg,N,hN,n₀,?_⟩
  obtain ⟨hc,hs⟩ := e.forecast d₀
  intro σ₁ hσ
  obtain ⟨K,_,hlev⟩ := Relay.Era.all_rungs (hc o) (hs o) hσ.1
  let d := max K (4*N+8)
  refine ⟨d,le_max_right ..,?_⟩
  intro D hD l hl c A₂ hA P Lmin
  refine Relay.Era.window (A := A) (m := m₀) (w := 44) (Λ := Q) (U := word₀) (V := fun s j => Lag.charge d₀ e.reading.R s j)
    (a := u) (t := c) (F := t.T.frame) (t₀ := p₀.G) (ε := p₀.α) (g := g₀) (T := N₀)
    (lab := mark₀) (hc := x.v.interior) (e := E) (a.inputs e.reading)
    (p₀.geometry N hN) L.small.le p₀.small L.cost hZ hz (zero_le_one.trans hG) hg
    hβ hB hσ.1 hσ.2 (zero_le_one.trans hH) (le_max_right ..) hD hl hA
    (charged e.reading d₀ o) ?_ (hw D hD l σ₁ hσ.1 c A₂ P) Lmin
  filter_upwards [hlev] with y hv v bv w bw n hn
  exact hv v bv w bw d (le_max_left ..) 0 n hn

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
