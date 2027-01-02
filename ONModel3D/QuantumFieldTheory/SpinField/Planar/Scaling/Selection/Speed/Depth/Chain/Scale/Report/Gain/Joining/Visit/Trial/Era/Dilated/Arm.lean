module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Range.Offset
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Rung
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Trace.Rungs

/-! Choose a single measured stage for all middle insertions. Its two accuracy requests and the minimum sensor depth remain independent of the chosen logarithmic depths. -/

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

variable (d₀ : Potential.Directions (Potential.Exact.profile a.C) x.s.setup.orthonormalBasis)

local notation "F₁" => t.T.frame
local notation "V₁" => fun s j => Lag.charge d₀ e.reading.R s j
local notation "I₁" => Lag.inserted d₀ e.reading.R word₀ mark₀

theorem Sheet.Report.Observation.middleStage (o : ℕ) :
    ∃ D₁ ≥ (1:ℝ), ∃ u : Fund ν t.T.book D₁ L.M L.C (3+6*L.δ) B₀,
    0 < ((B₀:ℕ):ℝ)^3*u.a.r ∧
    ∃ Z ≥ (1:ℝ), ∃ G ≥ (1:ℝ), ∃ β > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1,
    Z ≤ D₁ ∧ G ≤ D₁ ∧ ∃ N₁ ≥ 2, ∃ n₀ : ℕ,
    ∀ N ≥ N₁, ∀ C ≥ 2, ∀ P ≥ (1:ℝ), ∀ D ≥ TreeJet.Layout.budget m₀ N, ∀ Lmin : ℕ,
    ∀ E₁ ≥ (0:ℝ), ∀ E₂ : ℝ, ∀ M : ℕ, ∀ᶠ b in atTop, ∀ᶠ D₂ in atTop,
    ∃ σ₁ ∈ Set.Ioo (0:ℝ) 1, ∃ c : Budget u.u o 2 2 σ₁, ∃ d ≥ 4*N+8, ∀ᶠ s in g₀,
      let j := Meet.depth w₀ D₂ s
      Nonempty (Relay.Trace.Dilate.Ready (U := word₀) u c hν E L.R p₀.ρ
        x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior x.v.U.letter (layers Z₀)
        (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose (a.inputs e.reading).baseline
        mark₀ V₁ (s,j) C (C*j) ((N₀) s) N D n₀ (max L₀ Lmin) Lmin Z G β H
        (Relay.Trace.Column.request (Relay.Live.half u) m₀ σ₁ H (P+1)) P) ∧
      Relay.Era.Middle.Reserve F₁ u c C j (C*j) d (2*Meet.depth w₀ b s)
        E₁ E₂ (Meet.window w₀ s) (w₀ s^(M+2)) ∧
      Relay.Era.Middle.Columns F₁ t.T.book I₁ d s j (C*j) o σ₁ ∧
      Relay.Trace.Range.Available x.v.K N (C*j) B₀ L.R p₀.ρ F₁ t.T.book p₀.α := by
  have hl := a.live
  obtain ⟨D₁,hD₁,u,hρ,_,Z,hZ,G,hG,β,hβ,H,hH,L₀,hl₀,hz,hg,N₁,hN₁,n₀,hu⟩ := e.dilated d₀ o
  refine ⟨D₁,hD₁,u,hρ,Z,hZ,G,hG,β,hβ,H,hH,L₀,hl₀,hz,hg,N₁,hN₁,n₀,?_⟩
  intro N hN C hC P hP D hD Lmin E₁ hE E₂ M
  have hC₁ : 1 ≤ C := by omega
  have hw := a.C.axis.speed
  have ha := Relay.Trace.Range.available (p₀.geometry N (by omega)) x.v.interior L.small.le p₀.small
  filter_upwards [Relay.Era.Middle.arrange F₁ u hw a.nested.short hC hρ hE E₂ o M] with b hb
  filter_upwards [hb,eventually_ge_atTop 1] with D₂ h₂ hD₂
  obtain ⟨σ₁,hσ,h₁⟩ := h₂
  obtain ⟨c⟩ := Relay.Clock.prepare u.u o 2 2 σ₁
  obtain ⟨K,_,hk⟩ := e.rungs d₀ hC₁ hD₂ o hσ.1
  let d := max K (4*N+8)
  have hlate := (Relay.Era.Window.late hw a.nested.short hD₂).eventually
    (hu N hN D hD C hC₁ σ₁ hσ 2 c P (zero_le_one.trans hP) Lmin)
  have htop : Tendsto (fun s => C*Meet.depth w₀ D₂ s) g₀ atTop :=
    tendsto_atTop_mono (fun s => Nat.le_mul_of_pos_left _ hC₁) (Whitney.Read.depth_top hw hD₂)
  refine ⟨σ₁,hσ,c,d,le_max_right ..,?_⟩
  filter_upwards [h₁ c d,hlate,hk,htop.eventually ha] with s hs hv hc ht
  exact ⟨hv hs.1,hs.2,fun x hx y hy => hc x hx y hy d (le_max_left ..),ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
