module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extract the common lattice and length factors before interpolating. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Filter
open QFTInfra.Foundation (Point)
open scoped ContDiff

namespace Balance

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n k m : ℕ} {A B C D K L P R α β ε t z ρ : ℝ} {f : E → ℝ}


variable {a κ U Q Y H M : ℝ} {c x : Point 2}

def unit (a B κ : ℝ) := a^2 * (B^2)⁻¹ * (B^κ + B^(-κ))

def measure (a B κ K L C : ℝ) := K * unit a B κ * (C*L^C)

theorem unit_nonneg (a : ℝ) (hB : 0 < B) (κ : ℝ) : 0 ≤ unit a B κ := by
  unfold unit
  positivity

theorem measure_nonneg (a : ℝ) (hB : 0 < B) (κ : ℝ) (hK : 0 ≤ K)
    (hL : 1 ≤ L) (hC : 1 ≤ C) : 0 ≤ measure a B κ K L C := by
  have hu := unit_nonneg a hB κ
  exact mul_nonneg (mul_nonneg hK hu) (mul_nonneg (zero_le_one.trans hC)
    (rpow_nonneg (zero_le_one.trans hL) _))

theorem measure_mono (hB : 0 < B) (hK : 0 ≤ K) (hY : K ≤ Y)
    (hL : 1 ≤ L) (hC : 1 ≤ C) (hQ : C ≤ Q) :
    measure a B κ K L C ≤ measure a B κ Y L Q := by
  have hu := unit_nonneg a hB κ
  have hp := zero_le_one.trans hL
  have hq := zero_le_one.trans hC
  exact mul_le_mul (mul_le_mul_of_nonneg_right hY hu)
    (mul_le_mul hQ (rpow_le_rpow_of_exponent_le hL hQ) (rpow_nonneg hp _) (hq.trans hQ))
    (mul_nonneg hq (rpow_nonneg hp _)) (mul_nonneg (hK.trans hY) hu)

omit [NormedSpace ℝ E] in
theorem first (h : ∀ y, ‖y‖ ≤ 1 → Price m C K ε κ a B ρ L c x (f y))
    (hr : ρ ∈ Ioc (0:ℝ) 1) :
    Polar.Small f (measure a B κ K L C *
      exp (-(11/5)*(-log ρ)+(-3-ε)*log (depth c))) := by
  intro y hy
  refine (h y hy).1.trans_eq ?_
  rw [scale,measure,unit,exp_add,rpow_def_of_pos hr.1,rpow_def_of_pos (depth_pos c)]
  ring_nf

omit [NormedSpace ℝ E] in
theorem second (h : ∀ y, ‖y‖ ≤ 1 → Price m C K ε κ a B ρ L c x (f y))
    (hr : ρ ∈ Ioc (0:ℝ) 1) :
    Polar.Small f (measure a B κ K L C *
      exp (-(11/5)*(-log ρ)+C*log (depth c)-(5/2)*log (depth x))) := by
  intro y hy
  refine (h y hy).2.1.trans_eq ?_
  rw [scale,measure,unit,sub_eq_add_neg,exp_add,exp_add,rpow_def_of_pos hr.1,
    rpow_def_of_pos (depth_pos c),rpow_def_of_pos (depth_pos x)]
  ring_nf

omit [NormedSpace ℝ E] in
theorem third (h : ∀ y, ‖y‖ ≤ 1 → Price m C K ε κ a B 1 L c x (f y))
    (ht : min ‖c‖ ‖x-c‖ ≤ 5*L) :
    Polar.Small f (measure a B κ K L C * (depth c * depth x)^C / min (depth x) L^m) := by
  intro y hy
  refine ((h y hy).2.2 rfl ht).trans_eq ?_
  rw [scale,measure,unit,one_rpow]
  ring

end Balance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
