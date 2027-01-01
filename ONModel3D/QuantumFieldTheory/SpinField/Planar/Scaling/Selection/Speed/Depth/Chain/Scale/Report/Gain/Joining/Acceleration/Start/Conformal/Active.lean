module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Prepend
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Special
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Regular
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Vacant

/-! Covariance of the actual jet-valued insertion on every separated configuration, including the empty exterior. -/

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

local notation "Src" => source p w U.spectrum U.seed ψ u
local notation "χ" => U.charge M
local notation "π" => Selection.Return.Local.Response.lower a M ψ


attribute [local instance] jetContinuousMul

variable (ψ u)

def active (k : Fin q → Fin 2) (x : Cloud q) (y : Vector) := Src (region x) k y

theorem active_continuous (k : Fin q → Fin 2) (x : Cloud (q+1)) (hx : Function.Injective x) :
    ContinuousAt (prepend (active p w U ψ u k)) x := by
  let P (j : Fin r) := (Fin.cons (Smooth.neutral p w j)
    (label U.spectrum U.seed ∘ k) : Fin (q+1) → Label s)
  have he : prepend (active p w U ψ u k) =
      fun t => ∑ j, u j * Φ (Smooth.kernel a M (P j) (region t)) := by
    funext t
    unfold prepend active
    rw [source_read]
    have ht : front (t 0) (region (fun i => t i.succ)) = region t :=
      congrArg region (split_config t)
    rw [ht]
  rw [he]
  exact tendsto_finsetSum univ fun j _ => tendsto_const_nhds.mul
    (kernel_continuous π U.prepared.available (P j) x hx).tendsto

variable {ψ u} (hu : Moves a M w ψ u) (hc : U.seed.Cubic)
    (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
include hu hc hl

set_option maxHeartbeats 1600000 in
theorem active_rule (k : Fin (q+1) → Fin 2) :
    Rule (prepend (active p w U ψ u k)) (volumeLeg (q+1) (fun d => Φ (χ d))) := by
  apply prepend_rule
  · rw [U.charge_one,map_one]
  · intro a b ha hb
    rw [U.charge_mul _ a ha b hb,map_mul]
  · intro x y hx t
    have he : region (fun i => x i + t) = Smooth.translateReal t (region x) := by
      funext i
      exact add_comm _ _
    unfold active
    rw [he,add_comm y]
    exact source_translate p w U ψ u (x := region x) (y := y) hx k t
  · intro x y hx
    exact source_cube p w U ψ u hc _ k hx
  · intro x y hx d
    have he : region (d.val • x) = d.val • region x := rfl
    unfold active
    rw [he]
    exact scaled_at p w U hu hl (x := region x) (y := y) hx k d
  · intro x y hx b hy hb
    have ht : b ∈ domain (front y (region x)) := fun i => Fin.cases hy hb i
    unfold active
    rw [show region (specialMap b ∘ x) = moved (region x) b from rfl]
    exact source_special p w U hu hl (x := region x) (y := y) hx ht k

set_option maxHeartbeats 1000000 in
theorem source_change {z₁ z₂ : Spherical.Atlas.Space} (hz : ‖z₁‖ = 1) (hw : ‖z₂‖ = 1)
    {x : Cloud q} {y : Vector} (hx : Function.Injective (Fin.cons y x : Cloud (q+1)))
    (ha : ∀ i, x i ∈ openDomain z₁ z₂) (hy : y ∈ openDomain z₁ z₂) (k : Fin q → Fin 2) :
    (Spherical.Mixed.scale z₁ z₂ y).val^3 •
      ((∏ i, Φ (χ (Spherical.Mixed.scale z₁ z₂ (x i)).val)) *
        Src (region (change z₁ z₂ ∘ x)) k (change z₁ z₂ y)) = Src (region x) k y := by
  cases q with
  | zero => rw [vacant_any p w U hu,vacant_any p w U hu,mul_zero,smul_zero]
  | succ q =>
    exact prepend_change (active_rule p w U hu hc hl k)
      (fun _ h => charge_continuous w U π h) (active_continuous p w U ψ u k)
      hz hw hx ha hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
