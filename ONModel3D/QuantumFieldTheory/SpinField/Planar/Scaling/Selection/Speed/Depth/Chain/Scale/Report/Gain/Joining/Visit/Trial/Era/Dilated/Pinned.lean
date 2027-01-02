module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Double
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Reference.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Era.Dilated.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Middle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Trial.Lag.Pinned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Middle.Oriented.With

/-! Use one measured panel and one exterior price for designated and axial readings. The reference cutoff may depend on the selected accuracy, and both readings retain their own test costs. -/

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

local notation "K₀" => Lag.column x.s.setup.orthonormalBasis.toBasis t.T.result.solution I₁
local notation "R₀" => lagCut w₀ a.J' (rawColumn w₀ a.J' K₀) 0
local notation "hb₀" => Exchange.Inputs.baseline (a.inputs e.reading)
open Relay.Era.Middle (demand testPrice)
open Relay.Era.Middle.Oriented (heightPrice)

theorem Sheet.Report.Observation.axialStage_with (o : ℕ) :
    ∃ D₁ ≥ (1:ℝ), ∃ u : Fund ν t.T.book D₁ L.M L.C (3+6*L.δ) B₀,
    0 < ((B₀:ℕ):ℝ)^3*u.a.r ∧
    ∃ Z ≥ (1:ℝ), ∃ G ≥ (1:ℝ), ∃ β > (0:ℝ), ∃ H ≥ (1:ℝ), ∃ L₀ ≥ 1,
    Z ≤ D₁ ∧ G ≤ D₁ ∧ ∃ N₁ ≥ 2, ∃ n₀ : ℕ,
    ∀ B₃ : ℕ, ∀ σ₂ > (0:ℝ), ∃ E₁ ≥ (1:ℝ), ∀ E₂ E₃ : ℝ, ∀ P₀ : ℕ,
    ∀ N ≥ N₁, ∀ C ≥ 2, ∀ P ≥ (1:ℝ),
    ∀ D ≥ TreeJet.Layout.budget m₀ N, ∀ Lmin M : ℕ, ∀ᶠ b in atTop, ∀ᶠ D₂ in atTop,
    ∃ σ₁ ∈ Set.Ioo (0:ℝ) 1, ∃ c : Budget u.u o 2 2 σ₁, ∃ d ≥ 4*N+8, ∃ dref : ℕ, ∀ᶠ s in g₀,
      let j := Meet.depth w₀ D₂ s
      Nonempty (Relay.Trace.Dilate.Ready (U := word₀) u c hν E L.R p₀.ρ
        x.ψ x.e x.ξ (min x.τ (x.δ/2)) x.v.interior x.v.U.letter (layers Z₀)
        (TreeJet.Transfer.ring hν).choose (TreeJet.Thick.aperture hν).choose (a.inputs e.reading).baseline
        mark₀ V₁ (s,j) C (C*j) ((N₀) s) N D n₀ (max L₀ Lmin) Lmin Z G β H
        (Relay.Trace.Column.request (Relay.Live.half u) m₀ σ₁ H (P+1)) P) ∧
      Relay.Era.Middle.Reserve F₁ u c C j (C*j) d (2*Meet.depth w₀ b s)
        E₁ E₂ (Meet.window w₀ s) (w₀ s^(M+2)) ∧
      Relay.Era.Middle.Columns F₁ t.T.book I₁ d s j (C*j) o σ₁ ∧
      Relay.Trace.Range.Available x.v.K N (C*j) B₀ L.R p₀.ρ F₁ t.T.book p₀.α ∧
      Relay.Era.Middle.Paired_with x.v.K p₀.G mark₀ ((hb₀) s (-(j:ℤ))) ((V₁) s j) F₁ t.T.book p₀.α B₃ (C*j) o
        (demand F₁ B₀ C 1) P₀ σ₂ (Meet.window w₀ s) E₁ σ₁ (testPrice u C 2) ∧
      Relay.Era.Middle.Oriented.Exterior x.v.K mark₀ ((hb₀) s (-(j:ℤ))) F₁ t.T.book p₀.α B₃ C o
        (demand F₁ B₀ C 1+1) σ₂ (Meet.window w₀ s) E₁ σ₁ (heightPrice u C 2) ∧
      (∀ X : Modes x.v, ‖X‖ ≤ 1 → ∀ Y : Modes x.v, ‖Y‖ ≤ 1 →
        Lag.Puncture.Axial.Positions x.v.K ((hb₀) s (-(j:ℤ))) mark₀ ((V₁) s j) X Y dref
          (Relay.Layout.size m₀ (C*j)) o (σ₁*C) (Real.exp (-((demand F₁ B₀ C 1:ℝ)+1)*j))) ∧
      Density.Phase.Restored w₀ t.T.book t.T.result.solution I₁ e.reading.R R₀ E₁ E₂ o M s j ∧
      1 ≤ 2*Meet.depth w₀ b s ∧
      ∀ p₁ : Site, ‖p₁‖ ≤ t.T.frame.period^j*Real.exp (E₃*Meet.window w₀ s) →
        ‖p₁‖ ≤ t.T.frame.period^(C*j) := by
  obtain ⟨D₁,hD₁,u,hρ,Z,hZ,G,hG,β,hβ,H,hH,L₀,hl₀,hz,hg,N₁,hN₁,n₀,hu⟩ :=
    e.middleStage d₀ o
  refine ⟨D₁,hD₁,u,hρ,Z,hZ,G,hG,β,hβ,H,hH,L₀,hl₀,hz,hg,N₁,hN₁,n₀,?_⟩
  intro B₃ σ₂ hσ
  have hw := a.C.axis.speed
  obtain ⟨E₁,hE₁,h₁⟩ :=
    Relay.Era.Middle.Oriented.shared_with hw (e.middle d₀) e.recovery_with e.double B₃ hσ
  refine ⟨E₁,hE₁,?_⟩
  intro E₂ E₃ P₀ N hN C hC P hP D hD Lmin M
  have hh := hu N hN C hC P hP D hD Lmin E₁ (zero_le_one.trans hE₁) E₂ M
  filter_upwards [hh,eventually_ge_atTop 1] with b hb hb₁
  filter_upwards [hb,h₁,e.phase_restored d₀ E₁ E₂ o M,
    Relay.Era.Middle.centers F₁ hw E₃ hC,eventually_ge_atTop 1] with D₂ h₂ hd ht hp hD₂
  obtain ⟨σ₁,hσ₁,c,d,h₃,h₄⟩ := h₂
  let A₁ := demand F₁ B₀ C 1
  have hc : 0 < (C:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨dref,hpositions⟩ := e.references d₀ o C ((A₁:ℝ)+1) (σ₁*C) (mul_pos hσ₁.1 hc)
  have hlate := (Relay.Era.Window.late hw a.nested.short hD₂).eventually hpositions
  refine ⟨σ₁,hσ₁,c,d,h₃,dref,?_⟩
  have hr := hd o C A₁ (A₁+1) P₀ hC σ₁ hσ₁.1 (testPrice u C 2) (heightPrice u C 2)
  filter_upwards [h₄,hr,hlate,ht,hp,(Whitney.Read.depth_top hw hb₁).eventually_ge_atTop 1]
    with s hs hs₁ href hs₂ hs₃ hs₄
  exact ⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2,hs₁.1,hs₁.2,href,hs₂,by omega,hs₃⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Lookup.Symmetry.Interval.Leg.MeasuredTrial.Session.Record
end
