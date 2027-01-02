module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Measured

/-! Apply the phase estimate to a finite initial interval of coefficients. No phase, visit or direction enters the depth threshold. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Meet.Resolvent (Sequence)
open Actual Potential Lag Lag.Panel
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (z : ℝ) (a : Fin 2 → A → ℝ) (hz : ∀ i x, |a i x| ≤ 1)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "H" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "U₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (H t)

open Chain.Scale.Report (layers)
open Selection.Path
open Meet.Weight (actual)
open Network

variable {J : ℕ → ℝ}
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {Z₀ : ∀ s i, Lower (layers Z s i) κ}

local notation "B₀" => Test.tests A
local notation "M" => Meet.Detection.Cylinders.operator (Meet.Reading.Tests.cylinders B₀) D
local notation "E₀" => Row.base (Test.samples hκ Z₀) (Row.rows w J H) (D.pull v.K)
local notation "W" => Meet.Detection.Cylinders.words (Meet.Reading.Tests.cylinders B₀) E₀ R
local notation "V" => Meet.Posterior.Base.drift E₀ M R
local notation "θ" => fun (s j : ℕ) => Actual.Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => fun (s j : ℕ) => move (-(j:ℤ)) s

variable (hx : Label.Exact g (actual w J) (Row.base (Test.samples hκ Z₀)
      (Row.rows w J (measured_rows (Jet.row p.R p.F))) (D.pull v.K)) R)
    (hr : Compare.Response g (actual w J) (Row.base (Test.samples hκ Z₀)
      (Row.rows w J (measured_rows (Jet.row p.R p.F))) (D.pull v.K))
      (Test.tests A).mass ((Test.tests A).cylinders.operator D) R)

open Real (exp)
open Flow.Mark (Book)
open TreeJet (late)
variable {q : Letters A} {P : Letter.Pattern A → MvPowerSeries I ℝ}
    [g.NeBot] [DecidableEq I]
    (ha : Ray.Aligned g (layers Z) B.toBasis D P (Jet.row p.R p.F))
    (e : Letter.Experiment v.K B.toBasis D P q)
    (hw : PositiveScale g w) (hJ : Depth.Common g w J)
    {ρ : Type} [Fintype ρ] {F : Flow.Frame ρ} {b : Book ρ}
    {l : Filter ℕ} {j : ℕ → ℕ} {c : ℕ}

local notation "E" => inserted d R W (scaled z a)

variable [MeasurableSpace ρ] [DiscreteMeasurableSpace ρ]
    {ι : Type} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {N : Flow.Tuning ρ} {r₀ : ℕ} {o : F.Tables} {Y : Flow.Family → ℝ}
    (B' : F.Solvable ι N r₀ o Y) {J' : ℕ → ℝ}

local notation "K₀" => Lag.column B.toBasis B' E
local notation "P₀" => lagCut w J' (rawColumn w J' K₀) 0

open Reconcile.Projection.Column (Claim)
open scoped Topology

set_option maxHeartbeats 3800000
set_option maxRecDepth 6144

include hx hr ha e hw hJ hz in
theorem result (he : F.ends = b.ends) (hreal : Floors g Z (scaled z a))
    (hJ' : Depth.Common g w J')
    (hN : ∀ᶠ s in g, actual w J' s ≤ actual w J s)
    (hu : Depth.Uniform g w 4) (hn : ∀ s, 0 ≤ w s)
    (hS : J ≤ fun s => (Actual.Integrability.cap S s:ℝ))
    (hc : J ≤ fun s => (Actual.Integrability.cap (Horizon.reserve p.R) s:ℝ))
    (hK : RefinedField g w J' K₀)
    (hproj : ∀ q, Claim B' b E g (actual w J') q) :
    Signed g w b B' E R P₀ := by
  intro k L
  have hh := (eventually_all_finset (Finset.range (k+1))).mpr (fun q _ =>
    fixed d z a hz hx hr ha e hw hJ B' he hreal hJ' hN hu hn hS hc hK hproj q L)
  filter_upwards [hh] with D hD
  filter_upwards [(eventually_all_finset _).mpr hD] with s hs
  intro j t ht h hh x hx y hy q hq
  exact hs q (Finset.mem_range_succ_iff.mpr hq) t ht h hh x hx y hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
