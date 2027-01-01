module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal.Slot
import Mathlib.Tactic.Ring

/-! Only the velocity slot retains a volume Jacobian. Each magnetic leg contributes its own character. -/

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

theorem volume_cancel {b y : Vector} {x : Region q} (hb : b ∈ domain (front y x)) :
    weight (front y x) b * (∏ i, Real.exp (3 * Real.log (specialDenom b (positions x i)))) =
      (specialDenom b y)⁻¹ ^ 3 := by
  have hy : 0 < specialDenom b y := hb 0
  have hs : Real.exp (3 * Real.log (specialDenom b y)) = specialDenom b y ^ 3 := by
    simpa only [Nat.cast_ofNat,Real.exp_log hy] using
      Real.exp_natCast_mul 3 (Real.log (specialDenom b y))
  rw [weight,Fin.sum_univ_succ,← Real.exp_sum,← mul_sum,← Real.exp_add]
  change Real.exp (-3 * (Real.log (specialDenom b y) +
    ∑ i, Real.log (specialDenom b (positions x i))) +
    3 * ∑ i, Real.log (specialDenom b (positions x i))) = _
  rw [show ∀ a d : ℝ, -3 * (a + d) + 3*d = -(3*a) by intros; ring,Real.exp_neg,hs,inv_pow]

variable (hu : Moves a M w ψ u) (hl : Laws p w U.spectrum U.seed U.ratio (Selection.Return.Local.Response.lower a M ψ))
include hu hl

set_option maxHeartbeats 1200000 in
theorem source_special {x : Region (q+1)} {y b : Vector}
    (hx : front y x ∈ Smooth.separated (q+2)) (hb : b ∈ domain (front y x))
    (k : Fin (q+1) → Fin 2) :
    (specialDenom b y)⁻¹ ^ 3 • ((∏ i, Φ (U.charge M (specialDenom b (positions x i))⁻¹)) *
      source p w U.spectrum U.seed ψ u (moved x b) k (specialMap b y)) =
        source p w U.spectrum U.seed ψ u x k y := by
  let C : Fin (q+2) → (Fin r ⊕ Fin 2) → Jet ℂ n := Fin.cons (pad r n u) (fun i => color r n (k i))
  have h := pull_const (hl q) (fun _ hy => joint_at a M W φ U.prepared.available
    (region_separated (q := q+2) ▸ hy)) ((region_separated (q := q+2)).symm ▸ hx) hb C
  unfold pull C at h
  rw [slot_flow w U hu, moved_front, column_product p w U (ψ := ψ) _ k,
    Finset.prod_smul,smul_mul_assoc,smul_smul,volume_cancel hb] at h
  have hs (i) : Real.exp (-Real.log (specialDenom b (positions x i))) =
      (specialDenom b (positions x i))⁻¹ := by
    rw [Real.exp_neg,Real.exp_log (show 0 < specialDenom b (positions x i) from hb i.succ)]
  simp only [hs] at h
  refine h.trans ?_
  rw [source,incoming_extend]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Conformal
end
