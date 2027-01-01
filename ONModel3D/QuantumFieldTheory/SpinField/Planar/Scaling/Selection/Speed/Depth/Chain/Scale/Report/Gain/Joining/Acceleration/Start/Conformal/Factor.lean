module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Static
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Agreement

/-! Transport every nominal unit before reading the jet-valued word, including the invalid-word convention. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal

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

variable {z₁ z₂ : Spherical.Atlas.Space} {O : Family}

local notation "χ" => U.charge M
local notation "J" => Jet ℂ n
local notation "I₀" => density p w U ψ u
local notation "L₀" => U.read M Φ

theorem factor_place (M : ℕ) (z₁ z₂ : Spherical.Atlas.Space) (O : Family) :
    Short.Cubic.factor M U (place z₁ z₂ O) = Short.Cubic.factor M U O *
      ∏ i, U.charge M (scale z₁ z₂ (locations O i)).val := by
  rw [Short.Cubic.factor,Short.Cubic.factor,mul_assoc]
  refine congrArg (U.norm M ^ O.1 * ·) ?_
  rw [Short.units,Short.units,← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  change U.charge M (Spherical.Mixed.item z₁ z₂ (O.2 i)).first = _
  rw [Spherical.Mixed.first,U.charge_mul _ _ (scale _ _ _).property _ (O.2 i).first_pos,mul_comm]
  rfl

theorem colors_place (z₁ z₂ : Spherical.Atlas.Space) (O : Family) :
    colorAt (place z₁ z₂ O) = colorAt O := Spherical.Mixed.Magnetic.tags ..

variable (σ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
local notation "Ψ" => Pair.jetRead a M σ

theorem read_eq (O : Family) :
    Network.Flow.Mark.moment (U.read M Ψ) O =
      if Function.Injective (locations O) then Ψ (Short.Cubic.factor M U O) *
        Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ colorAt O) (region (locations O)))
      else 0 := by
  rw [Fields.read,Short.Free.functional_word,Short.Free.value,Short.moment,Short.Cubic.factor,
    map_mul,map_mul,map_pow,mul_assoc]
  rfl

set_option maxHeartbeats 1200000 in
theorem read_compatible (hc : U.seed.Cubic) (hl : Laws p w U.spectrum U.seed U.ratio σ)
    (hz : ‖z₁‖ = 1) (hw : ‖z₂‖ = 1) :
    Compatible (U.read M Ψ) (induced (U.read M Ψ) z₁ z₂) z₁ z₂ := by
  intro O hO
  rw [induced,LinearMap.comp_apply,AlgHom.toLinearMap_apply,Spherical.Mixed.lift_word]
  change Network.Flow.Mark.moment (U.read M Ψ) (place z₁ z₂ O) =
    Network.Flow.Mark.moment (U.read M Ψ) O
  rw [read_eq U σ,read_eq U σ,Spherical.Mixed.Magnetic.location,colors_place]
  by_cases he : Function.Injective (locations O)
  · erw [ite_eq_left he,ite_eq_left (Spherical.Mixed.Magnetic.injective hz hw he hO),
      factor_place,map_mul,map_prod,mul_assoc,word_change p w U σ hc hl hz hw he hO]
  have hn : ¬Function.Injective (change z₁ z₂ ∘ locations O) :=
    fun hi => he (fun _ _ hj => hi (congrArg (change z₁ z₂) hj))
  erw [ite_eq_right he,ite_eq_right hn]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
