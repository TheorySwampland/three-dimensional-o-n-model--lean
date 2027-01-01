module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Pulse

/-! For the actual stationary jet the ordinary price is chart independent. Its root response and each marked response transform as densities. -/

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

variable (ψ u G g₀)

def pointBranch (c : Atlas.Space) (x : Vector) : Branch (Space J) ℕ :=
  output b D 0 L₀ (H₀ x) G g₀ c (Atlas.chart c x)

def pointRoot (c : Atlas.Space) (x : Vector) :=
  (Template.read L₀ (H₀ x)).root (pointBranch p w U ψ u b D G g₀ c x)

def pointEdge (c : Atlas.Space) (m : ℕ) (x : Vector) :=
  (Template.read L₀ (H₀ x)).edge (pointBranch p w U ψ u b D G g₀ c x) m

theorem point_sum (c : Atlas.Space) (x : Vector) :
    (Template.read L₀ (H₀ x)).total (pointBranch p w U ψ u b D G g₀ c x) =
      pointRoot p w U ψ u b D G g₀ c x +
      ∑ m ∈ markSet g₀.word, pointEdge p w U ψ u b D G g₀ c m x :=
  decompose b D 0 L₀ (H₀ x) G g₀ c (Atlas.chart c x)

variable {ψ u G g₀} (hu : Moves a M w ψ u) (hc : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
    (hf : Fit G) (hp : g₀.Protected d G.ratio.val) (hd : 16*(G.protect*G.period) ≤ d)
    (hi : g₀.Internal d G.ratio.val)
    (hz : ‖z₁‖ = 1) (ht : g₀.Clearance (d/2) G.ratio.val z₁)
    (hw : ‖z₂‖ = 1) (hclear : g₀.Clearance (d/2) G.ratio.val z₂)
    {y : Vector} (hy : y ∈ openDomain z₁ z₂)
include hu hc hl hf hp hd hi hz ht hw hclear hy

local notation "j₀" => algebraMap ℝ J (Subtype.val (scale z₁ z₂ y)^3)
local notation "Y₀" => change z₁ z₂ y
local notation "P₀" => pointBranch p w U ψ u b D G g₀

set_option maxHeartbeats 1200000 in
theorem point_matched :
    Matched z₁ z₂ j₀ (P₀ z₁ y) (P₀ z₂ Y₀) := by
  have h : Agreement z₁ z₂ j₀ L₀ (H₀ y) (H₀ Y₀) (0 : Matrix κ κ J) 0 :=
    ⟨Conformal.read_compatible p w U φ hc hl hz hw,
     Conformal.pulse_compatible p w U hz hw hu hc hl hy,fun _ _ => (mul_zero _).symm⟩
  unfold pointBranch
  rw [Atlas.chart_change hz hw hy]
  exact output_match b D G _ h hf hp hd hi hz ht hw hclear

theorem point_root :
    (scale z₁ z₂ y).val^3 • pointRoot p w U ψ u b D G g₀ z₂ Y₀ =
      pointRoot p w U ψ u b D G g₀ z₁ y := by
  have h := (point_matched p w U b D hu hc hl hf hp hd hi hz ht hw hclear hy).root
    (Conformal.read_compatible p w U φ hc hl hz hw)
    (Conformal.pulse_compatible p w U hz hw hu hc hl hy)
  rw [← Algebra.smul_def] at h
  exact h.symm

theorem point_edge (j : ℕ) :
    (scale z₁ z₂ y).val^3 • pointEdge p w U ψ u b D G g₀ z₂ j Y₀ =
      pointEdge p w U ψ u b D G g₀ z₁ j y := by
  have h := (point_matched p w U b D hu hc hl hf hp hd hi hz ht hw hclear hy).edge
    (Conformal.read_compatible p w U φ hc hl hz hw)
    (Conformal.pulse_compatible p w U hz hw hu hc hl hy) j
  rw [← Algebra.smul_def] at h
  exact h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Stitch
end
