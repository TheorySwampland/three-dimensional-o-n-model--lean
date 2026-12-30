module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Wall.Decay
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A uniform reserve for the two kinds of letter law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect

/-- Uniform constants for a comparison of two sides. The last
three hypotheses budget all the geometric costs before absorption. -/
structure Rates (b g a J c κ H K C d : ℝ) (n : ℕ) : Prop where
  dim : 3 < b
  upper : b ≤ 4
  gain : 0 < g
  gap : 500000*g ≤ b-3
  allowance : 0 ≤ a
  extra : 2*a + 5 ≤ J
  margin : 0 < c
  narrow : c ≤ 1/100
  floor : 0 < κ
  unit : κ ≤ 1
  cuts : 1 ≤ H
  wall : 0 < K
  pos : 0 < d
  small : d ≤ 1
  extent : 1+(n:ℝ) ≤ d⁻¹
  base : 7 ≤ C
  rows : 2*(κ⁻¹)^27 ≤ C
  charge : (K+1)*H^3 ≤ C

namespace Rates

variable {b g a J c κ H K C d f o U : ℝ} {n : ℕ} {z : Site}

theorem low (h : Rates b g a J c κ H K C d n) : g ≤ 1/1000 :=
  by linarith only [h.upper,h.gap]

theorem one (h : Rates b g a J c κ H K C d n) : 1 ≤ C :=
  by linarith only [h.base]

theorem cube (h : Rates b g a J c κ H K C d n) : H^3 ≤ C := by
  have hh := zero_le_one.trans h.cuts
  exact (le_mul_of_one_le_left (pow_nonneg hh _) (le_add_of_nonneg_left h.wall.le)).trans h.charge

theorem cubic (h : Rates b g a J c κ H K C d n) : K*H^3 ≤ C := by
  have hh := zero_le_one.trans h.cuts
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (pow_nonneg hh _)).trans h.charge

theorem square (h : Rates b g a J c κ H K C d n) : K*H^2 ≤ C :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h.cuts (by decide : 2 ≤ (3:ℕ))) h.wall.le).trans
    h.cubic

theorem weaker (h : Rates b g a J c κ H K C d n) {u v : ℝ} (he : u ≤ v) : d^v ≤ d^u :=
  Real.rpow_le_rpow_of_exponent_ge h.pos h.small he

theorem additive (h : Rates b g a J c κ H K C d n) (hU : d^a ≤ U) {v : ℝ}
    (hv : v ≤ 5) : d^J ≤ d^v * U^2 := by
  have hd := h.pos
  refine (h.weaker (show v + a*2 ≤ J by linarith only [h.extra,hv])).trans ?_
  rw [Real.rpow_add hd,Real.rpow_mul hd.le,Real.rpow_two]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.rpow_nonneg hd.le _) hU _)
    (Real.rpow_nonneg hd.le _)

theorem tilted (h : Rates b g a J c κ H K C d n) (hU : d^a ≤ U) (hz : z ∈ box n) :
    d^J ≤ d^(20*g)*Wall.decay b z*U^2 := by
  have hd := h.pos
  have h₁ : d^(4:ℝ) ≤ Wall.decay b z := by
    have hr : 1+‖z‖ ≤ d⁻¹ :=
      (add_le_add le_rfl (Critical.mem_box_norm.mp hz)).trans h.extent
    have he := Real.rpow_le_rpow_of_nonpos (by positivity) hr
      (show -((b+3)/2) ≤ 0 by linarith only [h.dim])
    rw [Real.inv_rpow hd.le,Real.rpow_neg hd.le,inv_inv] at he
    exact (h.weaker (by linarith only [h.upper])).trans he
  have h₀ := h.additive hU (show 20*g+4 ≤ 5 by linarith only [h.low])
  rw [Real.rpow_add hd] at h₀
  exact h₀.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₁
    (Real.rpow_nonneg hd.le _)) (sq_nonneg _))

end Rates

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Reflect
end
