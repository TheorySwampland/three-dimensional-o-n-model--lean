module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Frame.Cell
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Account for the observing radius, the initial heat and the two
independent translation scales. This fixes the sign and the power of
the radius in the generator identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame

open Critical Filter Set
open QFTInfra.Foundation (Point)
open Real
open Scalar (Test)
open scoped Topology

variable {Q : FieldLaw 2} {c Δ r t a : ℝ} {f g k : Test Q c} {x y : Point 2}
open QFTInfra.CFT (axis)
variable {i : Fin 3} {u : Point 2}
variable {σ R b : ℝ}

def normalized (i : Fin 3) (σ R t : ℝ) : Coord → Coord :=
  scale R ∘ cell i σ t ∘ scale (1/R)

theorem normalized_zero (hR : 0 < R) (i : Fin 3) (σ : ℝ) (z : Coord) :
    normalized i σ R 0 z = z := by
  simp only [normalized,Function.comp_apply,cell_zero,one_div,scale_cancel hR]

theorem placement (hR : 0 < R) (ha : 0 < a) (hb : 0 < b)
    (hs : σ^2 = 1) (ht : 1-σ*t^2 ≠ 0) (i : Fin 3) (z : Coord) :
    localize i (R*σ*t) a (invert (normalized i σ R t (scale b z))) =
      invert (scale (b*(1-σ*t^2)/a^2) (localize i (-b/R*t) a z)) := by
  have hp : 1-σ*(σ*t)^2 ≠ 0 := by rw [mul_pow,hs,one_mul]; exact ht
  have hn (y : Coord) : move i (-(σ*t)) (move i (σ*t) y) = y := by
    simpa only [neg_neg] using move_cancel i (-(σ*t)) y
  simp only [normalized,localize,Function.comp_apply]
  rw [exchange,reflect hs,factor hs hp,mul_pow,hs,one_mul,mul_assoc R σ t,
    slide _ _ R⁻¹ (inv_ne_zero hR.ne'),mul_neg,inv_mul_cancel_left₀ hR.ne',
    hn,one_div]
  change scale a (scale R⁻¹ (scale (1-σ*t^2)⁻¹ (invert (move i (σ*(σ*t))
    (scale R⁻¹ (scale b z)))))) = _
  rw [← mul_assoc σ,← sq,hs,one_mul,multiply R⁻¹ b,slide i t (R⁻¹*b) (mul_ne_zero (inv_ne_zero hR.ne') hb.ne'),
    multiply R⁻¹ (1-σ*t^2)⁻¹,multiply]
  have he (p : ℝ) (x : Coord) : scale p (invert x) = invert (scale p⁻¹ x) := by
    rw [exchange,inv_inv]
  rw [he,multiply,multiply]
  congr 2
  · field_simp
  congr 1
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Frame
end
