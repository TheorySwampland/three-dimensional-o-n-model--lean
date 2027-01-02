module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Phase.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Era.Window.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Read.Window
import Mathlib.Tactic.Positivity

/-! Use the actual row at signed time and pay all three errors at one observation depth. The depth multiplier can subsequently be increased without changing the local experiment. -/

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
theorem fixed (he : F.ends = b.ends) (hreal : Floors g Z (scaled z a))
    (hJ' : Depth.Common g w J')
    (hN : ∀ᶠ s in g, actual w J' s ≤ actual w J s)
    (hu : Depth.Uniform g w 4) (hn : ∀ s, 0 ≤ w s)
    (hS : J ≤ fun s => (Actual.Integrability.cap S s:ℝ))
    (hc : J ≤ fun s => (Actual.Integrability.cap (Horizon.reserve p.R) s:ℝ))
    (hK : RefinedField g w J' K₀)
    (hproj : ∀ q, Claim B' b E g (actual w J') q) (k L : ℕ) :
    ∀ᶠ D₀ in atTop, ∀ᶠ s in g,
      let j := depth w D₀ s
      ∀ t : ℤ, 2*t.natAbs ≤ j → ∀ h : ℕ, (h:ℤ) = j+t →
      ∀ x, ‖x‖ ≤ 1 → ∀ y, ‖y‖ ≤ 1 →
        Estimate B' (fun c => Axis.observable b E s j (Axis.scale F 0 h) c x y k)
          (Phase.column R P₀ t s k (fun _ => x) y) (w s^L) := by
  obtain ⟨N₁,A₁,hA₁,c₁,hc₁,h₁⟩ := resolution B.toBasis hw hJ'
    (D := Projected b B' E k) (projection b B' E hproj k) hr.growth k
  obtain ⟨N₂,A₂,hA₂,c₂,hc₂,h₂⟩ := resolution B.toBasis hw hJ'
    (D := fun s h e => ∀ q ≤ k, ‖K₀ 0 h s q - P₀ s q‖ ≤ e) (finite hK k) hr.growth k
  filter_upwards [Relay.Era.Window.decay hw hc₁ (L+2),Relay.Era.Window.decay hw hc₂ (L+2),
    Relay.Era.Window.decay hw one_pos (L+2),eventually_ge_atTop 1] with D₀ hd₁ hd₂ hd hD
  have ht := Whitney.Read.depth_top hw hD
  have hW := cell_wide hw hJ hS hc le_rfl ht ((Contact.room hw hJ.nonneg hJ.room).interior D₀)
  obtain ⟨C,hC,hpoint⟩ := point d z a hz hx hr ha e hw hJ F hW hreal k
  have h₃ (A₀ : ℝ) := Actual.Residual.absorb_nat hw (Nat.lt_succ_self (L+1)) A₀
  filter_upwards [h₁,h₂,ht.eventually_ge_atTop (2*N₁+2*N₂),hpoint,room hw hJ' hu hn D₀,
    hN,nearby hw hJ' hN,hd₁,hd₂,hd,h₃ A₁,h₃ A₂,h₃ C,hw.pos,
    Actual.Residual.absorb_nat hw (Nat.lt_succ_self L) (factor B')]
    with s hp hf hmin hpoint hroom hN hmove he₁ he₂ he' hb₁ hb₂ hb hpos hcost
  intro j t ht h hh x hx' y hy
  have h₄ : t.natAbs ≤ actual w J' s := le_trans (by omega : t.natAbs ≤ j) hroom.1
  have h₅ : h ≤ actual w J' (move t s) := le_trans (by omega : h ≤ 2*j)
    (hroom.2 t (by omega))
  obtain ⟨e₁,he₀,he₁',he₁''⟩ := hp t h₄ j (by omega) ht h hh h₅
  obtain ⟨e₂,hf₀,he₂',he₂''⟩ := hf t h₄ j (by omega) ht h hh h₅
  have hy' := hpoint t (h₄.trans hN) (hroom.1.trans hN) h hh (by omega) (by omega)
    (h₅.trans (hmove t h₄)) x hx' y hy
  refine Estimate.mono (Phase.compare b B' E B.toBasis he hr.zero (fun i => ?_)
    (fun _ _ => inserted_grade _ _ _ _ _ _ _ _) (pow_nonneg hpos.le (L+1))
    (fun p => (hy' p).trans ((mul_le_mul_of_nonneg_left he' hC).trans hb))
    ⟨e₁,he₀,he₁'.trans ((mul_le_mul_of_nonneg_left he₁ hA₁).trans hb₁),he₁''⟩
    ⟨e₂,hf₀,he₂'.trans ((mul_le_mul_of_nonneg_left he₂ hA₂).trans hb₂),he₂''⟩ hx' hy) hcost
  exact (B.orthonormal.norm_eq_one i).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Phase
end
