module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Unit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Attached
import Mathlib.Tactic.Ring

/-! The hard and charge sensors vanish uniformly on a remote word. Every clipped reading can therefore use tuned exterior legs at their exact compensating valuation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture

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

open Letter.Period.Magnetic.Short (locations)
open Network.Flow (Family)
open Network.Flow.Mark (Interior moment)
open MeasureTheory
local notation "J" => Jet ℂ n
local notation "Z₀" => moment (U.read M Φ)
local notation "I₀" => density p w U ψ u
variable (hu : Moves a M w ψ u)
    {θ : Vector → Jet ℂ n} (hθ : Principal (V := U.spectrum) (f := U.seed) p w ψ u θ)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
    {O : Family} (ho : Network.Flow.Mark.Interior O)

open Weak (Approach)
open Network.Flow.Mark (Space word)
variable {κ : Type} (F : Network.Flow.Frame κ) (N : Network.Flow.Tuning κ)
    {q₀ : Spherical.Atlas.Space} {δ : ℝ} (hz : ‖q₀‖ = 1) (hδ : 0 < δ)
    (c : ℕ → Jet ℂ n)
local notation "L₀" => U.read M Φ
local notation "H₀" => Chain.pulse I₀
local notation "T₀" => (fun j y => Clip.test (Clip.charge F N j y) L₀ (H₀ y) (c j))
local notation "T₁" => (fun j y => Clip.test (sensor q₀ δ (Clip.width F N j) y) L₀ (H₀ y) (c j))

open Network.Flow (Item Plain)
open Network.Flow.Mark (word_join)
open Spherical.Mixed.Terminal (Same)
variable {l : ℕ} {X Y : Fin l → Item}
local notation "O₁" => (Sigma.mk l X : Family)
local notation "O₂" => (Sigma.mk l Y : Family)
local notation "χ" => U.charge M

variable (h : SamePoints X Y)
local notation "R₀" => (Φ) (ratio (M := M) U X Y)

local notation "t₀" => Clip.width F N
variable (hx : Plain (Sigma.mk l X : Family)) (hy : Plain (Sigma.mk l Y : Family))
    {Ω : Set Vector} (hg : Gap Ω (Sigma.mk l X : Family))
    (z₀ : Spherical.Atlas.Space)
local notation "K₀" => (fun j y => test (L₀) (H₀) (t₀ j) (t₀ j) (c j) z₀ y)

include h hx hy hg

omit hx hy in
theorem SamePoints.gap : Gap Ω (O₂) := by
  intro i
  have hp (t : Item) : t.pin.1 = t.center := by cases t <;> rfl
  have he := hg i
  change ∃ ε > 0, ∀ y ∈ Ω, ε ≤ QFTInfra.Foundation.radius (y-(Y i).pin.1)
  rw [hp,← h.center,← hp]
  exact he

theorem SamePoints.test :
    ∀ᶠ j in atTop, ∀ y ∈ Ω,
      Same (K₀ j y) (word J (O₁)) (R₀ • word J (O₂)) := by
  have hg' := h.gap hg
  filter_upwards [Gap.score F N z₀ hg hx,Gap.score F N z₀ hg' hy]
    with j hj hj' y hy' x
  change Aperture.test (L₀) (H₀) (t₀ j) (t₀ j) (c j) z₀ y (x * word J (O₁)) =
    Aperture.test (L₀) (H₀) (t₀ j) (t₀ j) (c j) z₀ y (x * (R₀ • word J (O₂)))
  induction x using Network.Flow.Mark.word_induction with
  | h v hv =>
    have hL := (h.join v).value U (ψ := ψ)
    have hK := (h.join v).pulse p w U (ψ := ψ) (u := u) (hv.join hx) (hv.join hy) y
    rw [ratio_join] at hL hK
    change H₀ y (word J (Network.Flow.join v (O₁))) =
      R₀ * H₀ y (word J (Network.Flow.join v (O₂))) at hK
    change L₀ (word J (Network.Flow.join v (O₁))) =
      R₀ * L₀ (word J (Network.Flow.join v (O₂))) at hL
    rw [mul_smul_comm,map_smul,smul_eq_mul,← word_join,← word_join,
      Aperture.test,Clip.test_word _ (L₀) (H₀ y) (c j) (hv.join hx),
      Clip.test_word _ (L₀) (H₀ y) (c j) (hv.join hy),
      Clip.score_join,Clip.score_join,hj y hy',hj' y hy',Clip.coefficient,Clip.coefficient,
      hL,hK]
    ring
  | ha x y hx hy => rw [add_mul,add_mul,map_add,map_add,hx,hy]
  | hs d x hx => rw [smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
