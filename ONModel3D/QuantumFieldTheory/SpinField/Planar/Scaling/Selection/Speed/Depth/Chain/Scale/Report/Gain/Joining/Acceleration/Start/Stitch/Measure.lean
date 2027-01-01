module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Volume

/-! The global marked sum and its root component are well defined on arbitrary measurable spherical pieces in any admissible chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch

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

open Spherical
open Spherical.Atlas (change openDomain)
open Spherical.Mixed (Graph scale)
open Network.Flow.Mark (Space Book)
open Network.Flow (Fit)
open Network.Flow.Room (markSet)
open Letter.Period.Magnetic.Insertion.Tree (Template Branch)
open Letter.Period.Magnetic.Insertion.Chain (pulse)

variable {κ : Type} [Fintype κ] (b : Book κ) (D : Module.End (Jet ℂ n) (κ → Jet ℂ n))
    {G : Network.Flow.Frame κ} {g₀ : Graph} {d : ℝ} {z₁ z₂ : Atlas.Space}

local notation "J" => Jet ℂ n
local notation "I₀" => density p w U ψ u
local notation "L₀" => U.read M Φ
local notation "H₀" => pulse I₀

variable (hu : Moves a M w ψ u) (hc : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
    (hf : Fit G) (hp : g₀.Protected d G.ratio.val) (hd : 16*(G.protect*G.period) ≤ d)
    (hi : g₀.Internal d G.ratio.val)
    (hz : ‖z₁‖ = 1) (ht : g₀.Clearance (d/2) G.ratio.val z₁)
    (hw : ‖z₂‖ = 1) (hclear : g₀.Clearance (d/2) G.ratio.val z₂)
    {E : Set Atlas.Space} (hE : MeasurableSet E)
include hu hc hl hf hp hd hi hz ht hw hclear hE

theorem root_across :
    Across E z₁ z₂ (pointRoot p w U ψ u b D G g₀ z₁) (pointRoot p w U ψ u b D G g₀ z₂) :=
  across hz hw hE (fun _ h => point_root p w U b D hu hc hl hf hp hd hi hz ht hw hclear h)

theorem edge_across (j : ℕ) :
    Across E z₁ z₂ (pointEdge p w U ψ u b D G g₀ z₁ j) (pointEdge p w U ψ u b D G g₀ z₂ j) :=
  across hz hw hE (fun _ h => point_edge p w U b D hu hc hl hf hp hd hi hz ht hw hclear h j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
