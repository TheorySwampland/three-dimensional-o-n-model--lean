module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Regular
import Mathlib.Tactic.Ring

/-! The same special conformal map acts on words without a velocity slot. The volume factors now cancel in every slot. -/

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
open Profile (place)

variable (σ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] RealJet n)
local notation "Ψ" => Pair.jetRead a M σ
local notation "χ" => U.charge M

theorem word_cancel {x : Region q} {b : Vector} :
    weight x b * (∏ i, Real.exp (3 * Real.log (specialDenom b (place x i)))) = 1 := by
  rw [weight,← Real.exp_sum,← mul_sum,← Real.exp_add,neg_mul,neg_add_cancel,Real.exp_zero]

set_option maxHeartbeats 1100000 in
theorem word_special (hl : Laws p w U.spectrum U.seed U.ratio σ)
    (k : Fin (q+2) → Fin 2) {x : Cloud (q+2)} (hx : Function.Injective x)
    (b : Vector) (hb : ∀ i, 0 < specialDenom b (x i)) :
    (∏ i, Ψ (χ (specialDenom b (x i))⁻¹)) *
      Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ k) (region (specialMap b ∘ x))) =
        Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ k) (region x)) := by
  let c i := spin r n (Pi.single (k i) 1)
  let ℓ i := Real.log (specialDenom b (x i))
  have he : evolved (region x) (Mixed.generator w U.ratio σ) c b =
      fun i => spin r n (Pi.single (k i) (Real.exp (3*ℓ i) • Ψ (χ (Real.exp (-ℓ i))))) :=
    funext fun i => column_scale U.prepared (ℓ i) (k i)
  have h := pull_const (hl q) (fun _ hy => joint_at a M W σ U.prepared.available
    (region_separated (q := q+2) ▸ hy)) (x := region x) ((region_injective _).mpr hx)
      (show b ∈ domain (region x) from hb) c
  have hw : weight (region x) b * (∏ i, Real.exp (3*ℓ i)) = 1 := word_cancel
  have hm := Mixed.magnetic p w U.spectrum U.seed σ
    (moved (region x) b) k (fun i => Real.exp (3*ℓ i) • Ψ (χ (Real.exp (-ℓ i))))
  have ht := Mixed.magnetic p w U.spectrum U.seed σ (region x) k (fun _ => 1)
  rw [prod_const_one,one_mul] at ht
  have hs (i) : Real.exp (-ℓ i) = (specialDenom b (x i))⁻¹ := by
    rw [Real.exp_neg,Real.exp_log (hb i)]
  rw [pull,he,hm,Finset.prod_smul,smul_mul_assoc,smul_smul,hw,one_smul] at h
  simp only [hs] at h
  exact h.trans ht

set_option maxHeartbeats 1000000 in
theorem word_cube (hc : U.seed.Cubic) (g : Planar.Recovery.Letter.Restart.Symmetry.Signed (Fin 3))
    (k : Fin q → Fin 2) {x : Cloud q} (hx : Function.Injective x) :
    Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ k)
      (region (Planar.Recovery.Letter.Restart.Symmetry.point g ∘ x))) =
    Ψ (Smooth.kernel a M (label U.spectrum U.seed ∘ k) (region x)) := by
  have hd := U.prepared.lower.trans U.prepared.upper
  let P := label U.spectrum U.seed ∘ k
  have ht (i : Fin q) (l) : Short.Scaled a M 1
      (Smooth.turn v r (g,1) ((P i).input l)) ((P i).input l) := by
    refine Short.Spin.turn_input a M U.spectrum U.seed U.prepared.available hd
      (g,1) (k i) (k i) 1 ?_ l
    have he := Short.Spin.rotate_cubic a M U.spectrum U.seed hd hc (g,1) (k i)
    rw [show (g,(1 : Planar.Recovery.Letter.Restart.Symmetry.Signed (Fin 2))).2.sign (k i) = 1 from rfl,
      map_one] at he
    exact he
  have h := Short.Spin.kernel_cube a M U.prepared.available (g,1) P P (fun _ => 1) ht hx
  rw [prod_const_one,one_mul] at h
  exact congrArg Ψ h.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
