module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Ordinary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Change

/-! Compare stationary ordinary magnetic moments in two arbitrary admissible charts before discarding any jet coefficient. -/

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

open Short (Cloud region)
open Spherical.Atlas (change openDomain)

attribute [local instance] jetContinuousMul

variable (σ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
    (hc : U.seed.Cubic) (hl : Laws p w U.spectrum U.seed U.ratio σ)
local notation "Ψ" => Pair.jetRead a M σ
local notation "χ" => U.charge M

include hc hl

set_option maxHeartbeats 1200000 in
theorem word_rule (k : Fin q → Fin 2) :
    Rule (fun x => Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ k) (region x)))
      (fun _ t => Ψ (χ t)) where
  one i := by rw [U.charge_one,map_one]
  mul i a b ha hb := by rw [U.charge_mul _ a ha b hb,map_mul]
  shift {x} hx t := by
    have he : region (fun i => x i + t) = Smooth.translateReal t (region x) := by
      funext i
      exact add_comm _ _
    rw [he,Smooth.kernel_translateReal a M U.prepared.available _ t
      (show region x ∈ Smooth.separated q from hx)]
  cube {x} hx := word_cube U σ hc signAxis k hx
  dilation {x} hx d := by
    rw [prod_const,card_univ,Fintype.card_fin]
    exact arc_scale U.prepared hl k x hx d
  special {x} hx b hb := by
    match q with
    | 0 =>
      rw [Finset.prod_of_isEmpty,one_mul,show specialMap b ∘ x = x from Subsingleton.elim ..]
    | 1 =>
      rw [single_zero U.prepared,single_zero U.prepared,map_zero,mul_zero]
    | q+2 => exact word_special p w U σ hl k hx b hb

theorem word_change {z₁ z₂ : Spherical.Atlas.Space} (hz : ‖z₁‖ = 1) (hw : ‖z₂‖ = 1)
    {x : Cloud q} (hx : Function.Injective x)
    (ha : ∀ i, x i ∈ openDomain z₁ z₂) (k : Fin q → Fin 2) :
    (∏ i, Ψ (χ (Spherical.Mixed.scale z₁ z₂ (x i)).val)) *
      Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ k) (region (change z₁ z₂ ∘ x))) =
        Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ k) (region x)) :=
  (word_rule p w U σ hc hl k).change (fun _ _ h => charge_continuous w U σ h)
    (kernel_continuous σ U.prepared.available _) hz hw hx ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
