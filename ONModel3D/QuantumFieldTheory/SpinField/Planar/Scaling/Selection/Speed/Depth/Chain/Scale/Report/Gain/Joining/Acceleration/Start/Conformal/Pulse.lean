module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Characters

/-! The insertion is a density on the same domain of admissible words as the ordinary magnetic read. Collisions remain zero on either side of the change. -/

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

open Letter.Period.Magnetic.Insertion.Chain (Apart pulse leafOf)
open Network.Flow.Mark (Space)

variable {y : Vector} (hz : ‖z₁‖ = 1) (hw : ‖z₂‖ = 1)

theorem apart_place (hz : ‖z₁‖ = 1) (hw : ‖z₂‖ = 1)
    (hO : Valid z₁ z₂ O) (hy : y ∈ openDomain z₁ z₂) :
    Apart (change z₁ z₂ y) (place z₁ z₂ O) ↔ Apart y O := by
  rw [Apart,Apart,Spherical.Mixed.Magnetic.location]
  constructor
  · rintro ⟨hi,hh⟩
    exact ⟨fun _ _ he => hi (congrArg (change z₁ z₂) he),
      fun i he => hh i (congrArg (change z₁ z₂) he)⟩
  rintro ⟨hi,hh⟩
  exact ⟨Spherical.Mixed.Magnetic.injective hz hw hi hO,
    fun i he => hh i (Spherical.Atlas.change_injOn hz hw (hO i) hy he)⟩

variable (hu : Moves a M w ψ u) (hc : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
include hu hc hl hz hw

set_option maxHeartbeats 1000000 in
theorem density_change (hO : Valid z₁ z₂ O) (hy : y ∈ openDomain z₁ z₂) (ha : Apart y O) :
    (scale z₁ z₂ y).val^3 • I₀ (place z₁ z₂ O) (change z₁ z₂ y) = I₀ O y := by
  have hi : Function.Injective (Fin.cons y (locations O) : Cloud (O.1+1)) :=
    Fin.cons_injective_iff.mpr ⟨fun ⟨j,hj⟩ => ha.2 j hj,ha.1⟩
  have h := source_change p w U hu hc hl hz hw hi hO hy (colorAt O)
  unfold density
  rw [Function.comp_apply,Function.comp_apply,Spherical.Mixed.Magnetic.location,
    colors_place,factor_place,map_mul,map_prod]
  change _ • ((Φ (Short.Cubic.factor M U O) * _) * _) = Φ (Short.Cubic.factor M U O) * _
  erw [mul_assoc,← mul_smul_comm,h]

set_option maxHeartbeats 1200000 in
theorem pulse_compatible (hy : y ∈ openDomain z₁ z₂) :
    Compatible (pulse I₀ y)
      ((algebraMap ℝ J ((scale z₁ z₂ y).val^3)) •
        induced (pulse I₀ (change z₁ z₂ y)) z₁ z₂) z₁ z₂ := by
  intro O hO
  have hL : Valid z₁ z₂ (leafOf O) := by
    intro i
    have h : (O.2 i).pin.1 = (O.2 i).center := by cases O.2 i <;> rfl
    change (O.2 i).pin.1 ∈ openDomain z₁ z₂
    rw [h]
    exact hO i
  have he : word J O = word J (leafOf O) := rfl
  have hs := fun {I O : Family} => Letter.Period.Magnetic.Recovery.Local.Word.exchange
    p w U ψ u (I := I) (O := O)
  erw [he,LinearMap.smul_apply,smul_eq_mul,← Algebra.smul_def,induced,
    LinearMap.comp_apply,AlgHom.toLinearMap_apply,Spherical.Mixed.lift_word,
    Chain.pulse_leaf I₀ hs _ (Chain.leaf_plain O),
    Chain.pulse_leaf I₀ hs _ (show Plain (place z₁ z₂ (leafOf O)) from fun _ => rfl),
    apart_place hz hw hL hy]
  split
  · exact density_change p w U hz hw hu hc hl hL hy ‹Apart y (leafOf O)›
  rw [smul_zero]

theorem pulse_change (hy : y ∈ openDomain z₁ z₂) {x : Space J} (hx : x ∈ allowed J z₁ z₂) :
    (scale z₁ z₂ y).val^3 • pulse I₀ (change z₁ z₂ y) (lift J z₁ z₂ x) = pulse I₀ y x := by
  have h := (pulse_compatible p w U hz hw hu hc hl hy).apply hx
  rw [LinearMap.smul_apply,smul_eq_mul,← Algebra.smul_def] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
