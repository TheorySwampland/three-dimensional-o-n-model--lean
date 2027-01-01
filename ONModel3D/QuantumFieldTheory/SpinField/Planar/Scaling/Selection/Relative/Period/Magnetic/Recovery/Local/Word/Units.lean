module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Word.Realize
import Mathlib.Tactic.Linarith

/-! Recover the original magnetic unit in both the inserted density and the low observation. The same jet multiplies every inward shell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word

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
local notation "b" => (width m:ℝ)




open UniqueCFT.Rigidity.Arc (RealJet)
open UniqueCFT.Rigidity.Profile (Vector Cutoff separation radialCut radialCut_cutoff)
open UniqueCFT.Rigidity.Ward (WardLaw pairAt logRadius)
open Letter.Packet.Field.Low (Outer)
open Smooth (Available Label Region separated)
open Letter.Period.Magnetic.Short.Spin (Seed label Prepared)
open NonGaussian (betaChi)
attribute [local instance] jetGroup jetSpace jetComplete

variable {a M} {n q : ℕ} {he : Outer v} {z : Selection.Return.Local.Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) {α : ℝ} {V : Spectrum s 3} {f : Seed v}
    {t : MvPowerSeries (Fin r) ℝ} {ν : Collision.State} {S₀ : LatticeFamily} {g : RealTest}


open UniqueCFT.Rigidity
local notation "Y" => labels p w (label V f)

open Letter.Period.Magnetic.Short (Cloud origin region locations tags)
open Letter.Period.Magnetic.Short.Free (Fields)
open Smooth (kernel neutral)
open Letter.Period.Magnetic.Germ (specialize)
open Network.Flow (Family)
open Network.Flow.Mark (Exterior Interior moment)
open scoped Matrix

variable (U : Fields a α) (ψ : QuotientRing (Fin r) a.drift (M+1) →ₐ[ℝ] RealJet (n+1))
    (u : Fin r → Jet ℂ n)

open Insertion MeasureTheory
open Critical (Spacing)
open Smooth (positions)
open QFTInfra.Foundation (radius)


open Network.Flow (Family Wide Plain)
open Network.Flow.Slot (Room Mass)
open UniqueCFT.Rigidity.Arc (realForm)
open Initial.Place (Valid)
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 1024
set_option maxRecDepth 3000

open Network.Flow (join)
open Network.Flow.Slot (scale)
open Letter.Period.Magnetic.Short (units)
variable {κ : Type} (F : Network.Flow.Frame κ) (O : Family) (i : Fin 2) (d : Spacing) (k : ℕ)
local notation "Y₀" => Pair.jetRead a (M+1) (lower a (M+1) ψ)

def ratio := Y₀ (U.charge (M+1) F.ratio.val)

theorem restore_unit :
    U.charge (M+1) F.ratio.val ^ k * U.charge (M+1) (scale F k*d).val =
      U.charge (M+1) d.val := by
  change _ * U.charge (M+1) ((scale F k).val*d.val) = _
  rw [← U.charge_pow _ _ F.ratio.property,
    ← U.charge_mul _ _ (pow_pos F.ratio.property _) _
      (mul_pos (scale F k).property d.property),
    Network.Flow.Slot.scale_val,mul_inv_cancel_left₀ (pow_ne_zero _ F.ratio.property.ne')]

theorem restore_factor :
    U.charge (M+1) F.ratio.val ^ k * Short.Cubic.factor (M+1) U (attach O i (scale F k*d)) =
      Short.Cubic.factor (M+1) U (attach O i d) := by
  rw [Short.Cubic.factor,Short.Cubic.factor,same_units,same_units]
  rw [mul_left_comm,mul_left_comm (U.charge _ _ ^ k),restore_unit]
  rfl

theorem restore_density (y : Vector) :
    (ratio U ψ F)^k * density p w U ψ u (attach O i (scale F k*d)) y =
      density p w U ψ u (attach O i d) y := by
  rw [density,density,Function.comp_apply,Function.comp_apply,
    same_locations O i _ d,same_color O i _ d]
  change (ratio U ψ F)^k * (Y₀ (Short.Cubic.factor (M+1) U (attach O i (scale F k*d))) * _) =
    Y₀ (Short.Cubic.factor (M+1) U (attach O i d)) * _
  rw [ratio,← mul_assoc,← map_pow,← map_mul,restore_factor]
  rfl

theorem moment_unit {O : Family} (ho : Interior O) :
    Jet.project n (specialize ψ (moment U.form O)) =
      Y₀ (Short.Cubic.factor (M+1) U O) *
        Jet.project n (Insertion.ordinary U ψ (Short.region (locations O)) (colorAt O)) := by
  rw [moment_eq U ψ ho,factor_eq,map_mul]
  rfl

theorem restore_moment (ho : Interior (attach O i d)) :
    (ratio U ψ F)^k * Jet.project n (specialize ψ (moment U.form (attach O i (scale F k*d)))) =
      Jet.project n (specialize ψ (moment U.form (attach O i d))) := by
  rw [moment_unit U ψ (interior O i d _ ho),moment_unit U ψ ho,
    same_locations O i _ d,same_color O i _ d,ratio,← mul_assoc,← map_pow,← map_mul,
    restore_factor]
  rfl

theorem ratio_small (hd : Δ < 1) :
    ∃ t : ℝ, Jet.constant ℂ n (ratio U ψ F) = (t:ℂ) ∧ |t| < F.ratio.val^3 := by
  refine ⟨F.ratio.val^Δ,Link.charge U (lower a (M+1) ψ) _,?_⟩
  have hb : 1 < F.ratio.val := one_lt_pow₀ F.period_gt F.long_pos
  rw [abs_of_pos (Real.rpow_pos_of_pos F.ratio.property Δ),← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt hb (by norm_num; linarith)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local.Word
end
