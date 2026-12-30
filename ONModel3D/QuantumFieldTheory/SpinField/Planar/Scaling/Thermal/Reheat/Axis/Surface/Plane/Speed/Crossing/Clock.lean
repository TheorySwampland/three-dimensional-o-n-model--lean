module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.WholeSample
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Rectangle.Crossing.LatticeClock
import Mathlib.Tactic.Ring

/-! The integral-rate clock agrees in the limit with the thermal time flow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra
open Light.Plane (count speed speed_pos speed_limit rowOn Framed nested nested_le)
open Lower.Crossing (R R_pos R_nat R_row R₀ R_atTop speed_lt_R)

open Complex
open Lower.Crossing (flow_power_error speed_ratio)

def latticeClock (b : ℕ → Band) (t : ℕ → ℝ) : Flow Light.Wave.Layer :=
  Light.Energy.flow fun p =>
    (Light.Energy.step (transfer (b p.1) p) (transfer_positive (b p.1) p)
      (transfer_norm (b p.1) p) (R_pos t p) (Real.exp_pos (-R t p))).choose

theorem latticeClock_step (b : ℕ → Band) (t : ℕ → ℝ) (p : Index) :
    (latticeClock b t).T p ((((R t p)⁻¹ : ℝ) : ℂ) * I) =
      (((1 + Real.exp (-R t p))⁻¹ : ℝ) : ℂ) •
        (transfer (b p.1) p + (Real.exp (-R t p) : ℂ) • 1) :=
  (Light.Energy.step (transfer (b p.1) p) (transfer_positive (b p.1) p)
    (transfer_norm (b p.1) p) (R_pos t p) (Real.exp_pos (-R t p))).choose_spec.1

theorem latticeClock_power (b : ℕ → Band) (t : ℕ → ℝ) (p : Index) (m : ℕ) :
    ‖(latticeClock b t).T p ((((m : ℝ) * (R t p)⁻¹ : ℝ) : ℂ) * I) -
      (transfer (b p.1) p)^m‖ ≤ (m : ℝ) * (Real.exp (-R t p) * 2) :=
  flow_power_error (latticeClock b t) p m (R_pos t p) (Real.exp_pos (-R t p))
    (transfer (b p.1) p) (transfer_norm (b p.1) p) (latticeClock_step b t p)

variable {t : ℕ → ℝ} {U : Ultrafilter ℕ} {V : Ultrafilter Index}

theorem latticeClock_heat (b : ℕ → Band)
    (hV : (V : Filter Index) ≤ Light.mesh U) (ht : Tendsto t U atTop) {s : ℝ} (hs : 0 < s) :
    (latticeClock b t).evolution V ((s : ℂ) * I) = (clock b t).evolution V ((s : ℂ) * I) := by
  have hraw : Tendsto (fun p => (count t s p.1 : ℝ)*(speed t p)⁻¹) V (𝓝 s) :=
    (Light.Energy.tick_limit hs).comp (speed_limit hV ht)
  have hm : Tendsto (fun p => (count t s p.1 : ℝ)*(R t p)⁻¹) V (𝓝 s) := by
    have hlim := hraw.mul (speed_ratio hV ht)
    rw [mul_one] at hlim
    refine hlim.congr fun p => ?_
    rw [mul_assoc,inv_mul_cancel_left₀ (speed_pos t p).ne']
  have hp : Tendsto (fun p => (count t s p.1 : ℝ)*(Real.exp (-R t p)*2)) V (𝓝 0) := by
    have hbase : Tendsto (fun r : ℝ => (2*s)*(r*Real.exp (-r))) atTop (𝓝 0) := by
      simpa only [Real.rpow_one,neg_one_mul,mul_zero] using
        (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 1 one_pos).const_mul (2*s)
    refine squeeze_zero (fun _ => mul_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Real.exp_pos _).le zero_le_two)) ?_ (hbase.comp (R_atTop hV ht))
    intro p
    have hcount : (count t s p.1 : ℝ) ≤ R t p*s :=
      (Nat.floor_le (mul_nonneg (speed_pos t p).le hs.le)).trans
        (mul_le_mul_of_nonneg_right (speed_lt_R t p).le hs.le)
    calc
      _ ≤ (R t p*s)*(Real.exp (-R t p)*2) :=
        mul_le_mul_of_nonneg_right hcount (mul_nonneg (Real.exp_pos _).le zero_le_two)
      _ = _ := by dsimp only [Function.comp_apply]; ring
  rw [clock_power b hV ht hs]
  exact (latticeClock b t).evolution_power V (R_pos t) (fun p => Real.exp_pos (-R t p))
    (fun p => transfer (b p.1) p) (fun p => transfer_norm (b p.1) p) (latticeClock_step b t) hs hm hp (fun _ => rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
