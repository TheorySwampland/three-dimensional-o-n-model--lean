module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing.Clock
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Exponentially accurate lattice samples for the row clock. -/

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

open Frequency (displacedSample)
open Lower.Crossing (rawPlus rawMinus raw_sample_error)

variable {t : ℕ → ℝ}
    {U : Ultrafilter ℕ} {V : Ultrafilter Index}

def latticeSample (b : ℕ → Band) (t : ℕ → ℝ)
    (X Y : operators Light.Wave.Layer) (x y : sections Light.Wave.Layer) (s : ℕ) (p : Index) (j : ℤ) : ℂ :=
  displacedSample (transfer (b p.1) p) (X.val p) (Y.val p) (x.val p) (y.val p)
    (s*(⌊speed t p⌋₊+1)) j

theorem raw_samples (b : ℕ → Band) (hV : (V : Filter Index) ≤ Light.mesh U)
    (ht : Tendsto t U atTop) (X Y : operators Light.Wave.Layer) (x y : sections Light.Wave.Layer) (s : ℕ) :
    ∀ᶠ p in V, ∀ j : ℕ, 0 < j → (j : ℝ) ≤ (s : ℝ)*R t p →
      let z : ℂ := ((j : ℝ)*(R t p)⁻¹ : ℝ)
      ‖rawPlus (latticeClock b t) X Y x y s p z - latticeSample b t X Y x y s p (j : ℤ)‖
          ≤ Real.exp (-(1/2)*R t p) ∧
      ‖rawMinus (latticeClock b t) X Y x y s p z - latticeSample b t X Y x y s p (-(j : ℤ))‖
          ≤ Real.exp (-(1/2)*R t p) := by
  obtain ⟨bX,hX⟩ := X.property
  obtain ⟨bY,hY⟩ := Y.property
  obtain ⟨bx,hx⟩ := x.property
  obtain ⟨by',hy⟩ := y.property
  let C := |bx| * |bX| * |bY| * |by'|
  have hbase : Tendsto (fun r : ℝ => (6*(s : ℝ)*C)*(r*Real.exp (-(1/2)*r))) atTop (𝓝 0) := by
    simpa only [Real.rpow_one,mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (1/2) (half_pos one_pos)).const_mul (6*(s : ℝ)*C)
  filter_upwards [(hbase.comp (R_atTop hV ht)).eventually_le_const zero_lt_one] with p hp j hj hjr
  let L : ℕ := s*(⌊speed t p⌋₊+1)
  have hL : (L : ℝ) = (s : ℝ)*R t p := by
    rw [R_nat]
    exact Nat.cast_mul ..
  have hjL : j ≤ L := by
    rw [← hL] at hjr
    exact Nat.cast_le.mp hjr
  have hcoef : ‖x.val p‖*‖X.val p‖*‖Y.val p‖*‖y.val p‖ ≤ C := by
    dsimp only [C]
    gcongr
    · exact (hx p).trans (le_abs_self _)
    · exact (hX p).trans (le_abs_self _)
    · exact (hY p).trans (le_abs_self _)
    · exact (hy p).trans (le_abs_self _)
  have hcost : 3*(L : ℝ)*(Real.exp (-R t p)*2)*C ≤ Real.exp (-(1/2)*R t p) := by
    have hexp : Real.exp (-R t p) =
        Real.exp (-(1/2)*R t p)*Real.exp (-(1/2)*R t p) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ = ((6*(s : ℝ)*C)*(R t p*Real.exp (-(1/2)*R t p)))*Real.exp (-(1/2)*R t p) := by
        rw [hL,hexp]
        ring
      _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hp
  have hError := raw_sample_error (latticeClock b t) X Y x y p (R_pos t p) hL hj hjL
    (mul_nonneg (Real.exp_pos (-R t p)).le zero_le_two) (transfer (b p.1) p)
    (transfer_norm (b p.1) p) (latticeClock_power b t p)
  have htotal : 3*(L : ℝ)*(Real.exp (-R t p)*2)*
      (‖x.val p‖*‖X.val p‖*‖Y.val p‖*‖y.val p‖) ≤ Real.exp (-(1/2)*R t p) :=
    (mul_le_mul_of_nonneg_left hcoef (by positivity)).trans hcost
  exact ⟨hError.1.trans htotal,hError.2.trans htotal⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Speed.Crossing
end
