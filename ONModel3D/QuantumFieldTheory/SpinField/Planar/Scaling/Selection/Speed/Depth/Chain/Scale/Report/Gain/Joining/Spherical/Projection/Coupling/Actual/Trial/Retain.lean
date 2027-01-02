module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Spectator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Coupling.Actual.Trial.Preserves

/-! Pass to the missing spectator at a physical untagged row. Its
retained support supplies the domain for bounded convergence. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
open Selection.Letter.Period.Magnetic Selection.Letter.Period.Magnetic.Insertion
open Selection.Return.Local Selection.Return.Local.Response
open Letter.Period.Magnetic.Axis Letter.Period.Magnetic.Axis.Mixed

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open UniqueCFT.Rigidity.Arc (QuotientRing Jet)
open Module MvPowerSeries Finset
open LocalTest (regular blend)
open Band.Path (amount amount_mono amount_nonneg pathRate pathRate_nonneg)
open Band (Frame Spectrum)
open Digit.Hole (ShiftedTail radius)
open Filter
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT UniqueCFT.Rigidity
open Smooth (positions)
open Ward (flow flow_fixed dilation_scale)
open Letter.Period.Magnetic.Short.Free (Fields)
variable (U : Fields a α) {ψ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet (n+1)}
    {u : Fin r → Jet ℂ n}

local notation "W" => labels p w (label U.spectrum U.seed)
local notation "φ" => Selection.Return.Local.Response.lower a M ψ
local notation "Φ" => Pair.jetRead a M φ

open Short (Cloud region locations)
open Network.Flow (Family Plain)
open Network.Flow.Mark (word)
open Spherical.Atlas (change openDomain)
open Spherical.Mixed (scale place lift induced)
open Spherical.Mixed.Magnetic (Valid Compatible allowed)


local notation "χ" => U.charge M
local notation "J" => Jet ℂ n
local notation "I₀" => density p w U ψ u
local notation "L₀" => U.read M Φ

variable (σ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
local notation "Ψ" => Pair.jetRead a M σ


open Spherical
open Network.Flow.Mark (Space moment)
open QFTInfra.Foundation (Point)
attribute [local instance] Conformal.jetContinuousMul
local notation "F₀" => U.read M (Ψ)


open Spherical.Mixed.Magnetic (allowed)
open Letter.Period.Magnetic (N)
open Network

open Spherical.Atlas (Cell)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter.Activation.Record.Arc
open Network.Flow.Mark (Book)
open Finset
variable {κ : Type} [Fintype κ] {F : Network.Flow.Frame κ} {P : Spherical.Projection.Registration.Model F} {k : ℕ}
    {A₀ : Finset (Cell k)} {q₀ : Cell k}
    {z₁ z₂ : Atlas.Space} (b : Book κ) (D₀ : Module.End (Jet ℂ n) (κ → Jet ℂ n))
local notation "s₀" => (1/(k:ℝ))
local notation "V₀" => Surface.Chart P k
local notation "owned" => (fun x y : Surface.Chart P k => Preserves P q₀ x.val y.val)
local notation "X₀" => (fun g : Surface.Chart P k => g.val.state z₁ b (F₀) D₀ F)
variable (μ : Module.Dual ℝ (Jet ℂ n)) (e : Space (Jet ℂ n))
    (c : Surface.Chart P k → ℝ) {R₀ : Global.Chart.Rows P k}
    {f : Point 2 → Table.Map (Surface.Chart P k)} {B₀ : ℝ}
local notation "e₀" => (fun t => displace J z₁ z₂ t e)

set_option maxHeartbeats 1400000 in
theorem row_limit (hc : U.seed.Cubic) (hl : Laws p w U.spectrum U.seed U.ratio σ)
    (hF : Network.Flow.Fit F) (hR : Global.Chart.Retains R₀)
    (i : ℕ) (g : V₀) (hg : P.Valid Cell.center s₀ A₀ g.val)
    (hz : ‖z₁‖ = 1) (hw : ‖z₂‖ = 1)
    (h₁₂ : DualClearance P (insert q₀ A₀) z₁ z₂)
    (hf : ∀ x, owned g x → f 0 x = c x * μ (F₀ (X₀ x * e)))
    (ht : ∀ᶠ t in 𝓝[≠] (0 : Point 2), ∀ x, owned g x →
      f t x = c x * μ (F₀ (X₀ x * e₀ t)))
    (hb : 0 ≤ B₀)
    (hu : ∀ᶠ t in 𝓝[≠] (0 : Point 2), ∀ x, owned g x → ‖f t x‖ ≤ B₀) :
    Tendsto (fun t => N.eval _ (R₀ q₀ i g) (f t)) (𝓝[≠] 0)
      (𝓝 (N.eval _ (R₀ q₀ i g) (f 0))) := by
  have hL := Conformal.read_compatible p w U σ hc hl hz hw
  exact spectator_limit U σ z₁ z₂ (X₀) c μ e (preserves_measurable P q₀ g.val)
    (retains_all hR q₀ i g) (fun _ hx => h₁₂.allowed b (F₀) D₀ hL hF (hx _ hg) hz hw)
    hf ht hb hu

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Polar
end
