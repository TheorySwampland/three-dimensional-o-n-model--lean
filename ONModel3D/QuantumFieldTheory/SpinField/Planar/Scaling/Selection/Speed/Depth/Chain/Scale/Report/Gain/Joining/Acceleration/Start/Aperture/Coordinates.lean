module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Terminal.Fee
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Plain

/-! Changing the units of a word without moving points or changing colors multiplies the stationary value and the insertion density by the same factor. -/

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

structure SamePoints {l : ℕ} (X Y : Fin l → Item) : Prop where
  center : ∀ i, (X i).center = (Y i).center
  color : ∀ i, (X i).pin.2.2 = (Y i).pin.2.2

variable (h : SamePoints X Y)

include h in
theorem SamePoints.join (O : Family) :
    SamePoints (Fin.append O.2 X) (Fin.append O.2 Y) where
  center i := by
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,h.center]
  color i := by
    cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right,h.color]

def ratio (X Y : Fin l → Item) := ∏ i, U.charge M ((X i).first/(Y i).first)

theorem ratio_join (O : Family) :
    ratio (M := M) U (Fin.append O.2 X) (Fin.append O.2 Y) = ratio (M := M) U X Y := by
  rw [ratio,Fin.prod_univ_add]
  simp only [Fin.append_left,Fin.append_right,div_self (Item.first_pos _).ne',
    U.charge_one,prod_const_one,one_mul,ratio]

theorem ratio_units :
    Short.units (χ) (O₁) = ratio (M := M) U X Y * Short.units (χ) (O₂) := by
  rw [Short.units,Short.units,ratio,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change U.charge M (X i).first = _ * U.charge M (Y i).first
  rw [← U.charge_mul M _ (div_pos (X i).first_pos (Y i).first_pos) _ (Y i).first_pos,
    div_mul_cancel₀ _ (Y i).first_pos.ne']

theorem ratio_factor :
    Short.Cubic.factor M U (O₁) = ratio (M := M) U X Y * Short.Cubic.factor M U (O₂) := by
  rw [Short.Cubic.factor,Short.Cubic.factor,ratio_units U (Y := Y),mul_left_comm]

include h

theorem SamePoints.locations :
    Short.locations (O₁) = Short.locations (O₂) :=
  funext h.center

theorem SamePoints.colorAt :
    Letter.Period.Magnetic.Insertion.colorAt (O₁) = Letter.Period.Magnetic.Insertion.colorAt (O₂) :=
  funext h.color

theorem SamePoints.tags (W₁ : Fin 2 → Smooth.Label s) :
    Short.tags W₁ (O₁) = Short.tags W₁ (O₂) :=
  funext fun i => congrArg W₁ (h.color i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Aperture
end
