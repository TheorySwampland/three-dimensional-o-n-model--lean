module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Signed.Environment

/-! Absorb an arbitrary table of initial squared radii in the
couplings. Every ordinary word, including each returning word,
retains exactly the two exterior radius factors. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit

open NonGaussian.Bridge Chain Thermal.Length
open Chain.Signed (environment environment_vacuum integrate_scale rate_scale)
open scoped ENNReal

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
    (g : NonGaussian.Bridge.Graph V E) {q : V → ℝ}

theorem ordinary_scale (hq : 0 ≤ q) (x y : V) (w : List V) :
    ordinary g q x y w = ENNReal.ofReal (Real.sqrt (q x) * Real.sqrt (q y)) *
      ordinary (environment g q) 1 x y w := by
  have hv : Z (environment g q) = fun r => Z g (q * r) :=
    funext fun _ => congrArg ENNReal.ofReal (environment_vacuum g hq)
  have he : Z g q = Z (environment g q) 1 := by simp only [hv, mul_one]
  apply (ENNReal.mul_right_inj (Z_pos g q).ne' (Z_top g q)).mp
  rw [← bare_vacuum, mul_left_comm (Z g q), he, ← bare_vacuum, hv]
  have hi := integrate_scale hq w (Z g) 1
  rw [mul_one] at hi
  rw [hi]
  cases w with
  | nil => simp [Chain.bare]
  | cons i w =>
    rw [Chain.bare, Chain.bare]
    split
    · next h => rw [← mul_assoc, rate_scale g hq, h.2, h.1, mul_assoc]
    · simp

theorem visit_scale (hq : 0 ≤ q) (x y : V) (A : V → Prop) :
    Arrival.visit g q x y A = ENNReal.ofReal (Real.sqrt (q x) * Real.sqrt (q y)) *
      Arrival.visit (environment g q) 1 x y A := by
  rw [Arrival.visit, Arrival.visit, tested, tested, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun w => by rw [ordinary_scale g hq, mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Hit
