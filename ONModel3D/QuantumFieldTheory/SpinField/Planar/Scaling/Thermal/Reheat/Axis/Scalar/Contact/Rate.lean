module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Power.Row.Current
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The loss on a moving row gains a positive power after
division by the squared ratio of its ordinary magnetic legs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open Equator.Window.Ramp.Budget Equator.Window.Ramp.Budget.Trial
open Plan.Scale (leg)
open Relay
open Infrared.Panel.White

open Plan.Scale (relative relative_ratio)
open FixedCenter.Large.Cylinder (sq_integral_mul_le)

def ratio (b : Length.Band) (l d : ℕ) := leg (XY.freeState b) d / leg (XY.freeState b) l

def saving (α : ℝ) (l d : ℕ) := ((l:ℝ)/d)^α

theorem ratio_pos (b : Length.Band) (l d : ℕ) : 0 < ratio b l d :=
  div_pos (Wired.leg_pos b d) (Wired.leg_pos b l)

theorem saving_nonneg (α : ℝ) (l d : ℕ) : 0 ≤ saving α l d :=
  Real.rpow_nonneg (by positivity) _

private theorem row_rate {b : Length.Band} {l d : ℕ} {B α : ℝ}
    (h : Power.Row (XY.freeState b) α B d) (hl : 1 ≤ l) (hd : l ≤ d) :
    cost (XY.freeState b) l d ≤ (B * ratio b l d * saving α l d)^2 := by
  let ν := XY.freeState b
  have hp (n : ℕ) : 0 < relative ν n := div_pos (h.free.amplitude_pos n) (h.free.axial_pos n)
  have hl' : 0 < (l:ℝ) := Nat.cast_pos.mpr hl
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (hl.trans hd)
  have ht : relative ν d / relative ν l ≤ B * saving α l d := by
    have hg := h.gain l d hl hd le_rfl
    rw [← mul_div_assoc,le_div_iff₀ (hp d)] at hg
    rw [saving,← inv_div (d:ℝ) (l:ℝ),Real.inv_rpow (by positivity),← div_eq_mul_inv,
      div_le_div_iff₀ (hp l) (Real.rpow_pos_of_pos (div_pos hd' hl') _),mul_comm]
    exact hg
  have he : cost ν l d = (ratio b l d * (relative ν d / relative ν l))^2 := by
    rw [mul_pow,ratio,div_pow,Wired.leg_sq,Wired.leg_sq,relative_ratio,cost]
    have h₁ := h.free.axial_pos l
    have h₂ := h.free.axial_pos d
    dsimp only [ν]
    field_simp
  rw [he,mul_comm B, mul_assoc]
  exact pow_le_pow_left₀ (mul_pos (ratio_pos b l d) (div_pos (hp d) (hp l))).le
    (mul_le_mul_of_nonneg_left ht (ratio_pos b l d).le) 2

/-- The error is the squared Hellinger loss for the actual conditional
law of the spins in the inner cube. -/
theorem rate :
    ∃ (L : ℕ) (K α : ℝ), 2 ≤ L ∧ 1 ≤ K ∧ 0 < α ∧
      ∀ (b : Length.Band) (o : Site) (l d : ℕ), 1 ≤ l → L*l ≤ d →
        (8:ℝ)*d*m b ≤ 1 →
        let ν := XY.freeState b
        let D := move o (box d)
        let A := move o (box l)
        (∫ σ, error b ν D A (signal b ν D A) σ ∂ν.toMeasure) ≤
          (K * ratio b l d * saving α l d)^2 := by
  obtain ⟨L,C,hL,hC,h⟩ := Kernel.approximation Current.bounded_twist 2 even_two (by decide)
  obtain ⟨α,B,hα,_,hB,hrow⟩ := Power.rows_of_current Current.bounded_twist
  refine ⟨L,C*B,α,hL,one_le_mul_of_one_le_of_one_le hC hB,hα,?_⟩
  intro b o l d hl hld hm ν D A
  have hd := (Nat.le_mul_of_pos_left l (show 0 < L by omega)).trans hld
  have hr := hrow b b.property d (by linarith only [hm])
  have he := continuous_error b ν D A (continuous_signal b ν D A)
  have hi : (∫ σ, error b ν D A (signal b ν D A) σ ∂ν.toMeasure)^2 ≤
      ∫ σ, error b ν D A (signal b ν D A) σ ^ 2 ∂ν.toMeasure := by
    simpa using sq_integral_mul_le (ρ := ν.toMeasure) he (continuous_const (y := (1:ℝ)))
  have hc := Kernel.cost_pos b l d
  refine (le_of_sq_le_sq (hi.trans (h b o l d hl hld hm))
    (mul_nonneg (zero_le_one.trans hC) hc.le)).trans ?_
  refine (mul_le_mul_of_nonneg_left (row_rate hr hl hd) (zero_le_one.trans hC)).trans ?_
  rw [mul_assoc C B, mul_assoc C, mul_pow C]
  exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by decide : (2:ℕ) ≠ 0)) (sq_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Contact
end
