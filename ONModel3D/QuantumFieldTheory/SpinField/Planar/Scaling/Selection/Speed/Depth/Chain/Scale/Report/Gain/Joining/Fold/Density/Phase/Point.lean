module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Tail
import Mathlib.Tactic.Positivity

/-! At both signs of the relative time the entire template uses the same new visit. Compare each physical marker before either of the finite changes of basis. -/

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

omit [Fintype ρ] in
include hx hr ha e hw hJ hz in
set_option maxHeartbeats 2500000 in
theorem point (F : Flow.Frame ρ) (hW : Horizon.Wide g l w J (cellScale j) p.R S)
    (hreal : Floors g Z (scaled z a)) (k : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ s in l, ∀ t : ℤ, t.natAbs ≤ actual w J s →
      j s ≤ actual w J s → ∀ h : ℕ, (h:ℤ) = j s+t → j s/2 ≤ h → h ≤ 2*j s →
      h ≤ actual w J (move t s) → ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 → ∀ u,
        let v := Lag.marks F 0 h u
        |Lag.volume F 0 h * (coeff k (E s (j s) v x y) -
          coeff k (Lag.pull B.toBasis (Lag.Ordinary.argument R s t)
            (fun i z => E (move t s) h v z (B i)) x y))| ≤ C * exp (-1*(j s:ℝ)) := by
  obtain ⟨C,hC,hb⟩ := tail F z a hz d hW hreal hr.growth k
  refine ⟨C,hC,?_⟩
  filter_upwards [(visit d (scaled z a) hx hr ha e hw hJ k).filter_mono hW.sub,
    (inserted_at d (scaled z a) hx hr).filter_mono hW.sub,hb,(cell_top hW).eventually_ge_atTop 2]
    with s hs hu hb hj t ht hn h hh h₁ h₂ h₃ x bx y by' u
  intro v
  rw [hs _ ht _ hn h hh h₃ (by omega),hu (j s) hn (by omega)]
  exact hb h h₁ h₂ u x bx y by'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
