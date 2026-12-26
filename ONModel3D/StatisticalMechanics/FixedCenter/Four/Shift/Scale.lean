module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift.Leaf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Rescaling every leaf radius by the same positive number acts on
both couplings at once. The two Jacobians cancel in the logarithms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift

open PhaseDiagram Leaf

variable {V E : Type} {α T : Side E → ℝ} {s : ℝ}

theorem pos_scaled (T : Side E → ℝ) (z : ℝ) : Pos (Real.exp z • T) ↔ Pos T := by
  simp only [Pos, Pi.smul_apply, smul_eq_mul, mul_pos_iff_of_pos_left (Real.exp_pos _)]

theorem strength_scaled (α T : Side E → ℝ) (s z : ℝ) :
    strength α s (Real.exp z • T) = fun a => Real.exp z * strength α s T a := by
  funext a
  simp only [strength, Pi.smul_apply, smul_eq_mul]
  split <;> ring

private theorem logRadial_scaled (a : ℝ) (hs : 0 < s) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    logRadial a s (Real.exp z * r) =
      logRadial a s r + z - (Real.exp (z + z) - 1) / (2*s) * r^2 := by
  rw [logRadial, logRadial, mul_div_assoc, Real.log_mul (Real.exp_pos _).ne'
    (div_pos hr hs).ne', Real.log_exp, Real.exp_add]
  ring

variable [Fintype V] [Fintype E]

def moved (u v : E → V) (α : Side E → ℝ) (s z : ℝ) (T : Side E → ℝ) :=
  Real.exp z ^ Fintype.card (Side E) * density u v α 0 s (Real.exp z • T)

def ratio (u v : E → V) (α : Side E → ℝ) (s z : ℝ) (T : Side E → ℝ) :=
  Fintype.card (Side E) * z +
    Real.log (density u v α 0 s (Real.exp z • T)) - Real.log (density u v α 0 s T)

theorem moved_pos (u v : E → V) (α : Side E → ℝ) (s z : ℝ) (T : Side E → ℝ) :
    0 < moved u v α s z T :=
  mul_pos (pow_pos (Real.exp_pos _) _) (density_pos _ _ _ _ _ _)

theorem exp_ratio (u v : E → V) (α : Side E → ℝ) (s z : ℝ) (T : Side E → ℝ) :
    density u v α 0 s T * Real.exp (ratio u v α s z T) = moved u v α s z T := by
  rw [ratio, Real.exp_sub, Real.exp_add, Real.exp_natCast_mul, Real.exp_log (density_pos _ _ _ _ _ _),
    Real.exp_log (density_pos _ _ _ _ _ _), mul_div_cancel₀ _ (density_pos _ _ _ _ _ _).ne']
  rfl

theorem ratio_eq (u v : E → V) (α : Side E → ℝ) (hs : 0 < s)
    (hT : Pos T) (z : ℝ) :
    ratio u v α s z T = 2 * Fintype.card (Side E) * z -
      (Real.exp (z + z) - 1) / (2*s) * (∑ i, T i^2) +
      G (charge u v) (fun e => Real.exp z * strength α s T e) -
      G (charge u v) (strength α s T) := by
  simp only [ratio, density, Real.log_exp, Pi.smul_apply, smul_eq_mul,
    logRadial_scaled _ hs (hT _), logZ_eq, strength_scaled, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum]
  ring

theorem ratio_pair (u v : E → V) (α : Side E → ℝ) (hs : 0 < s) (hT : Pos T) (y : ℝ) :
    ratio u v α s (2*y) T + ratio u v α s (-2*y) T =
      gap (charge u v) (strength α s T) y - expense s y T := by
  rw [ratio_eq u v α hs hT, ratio_eq u v α hs hT, gap, expense,
    show 2*y + 2*y = 4*y by ring, show -2*y + -2*y = -4*y by ring]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Shift
end
