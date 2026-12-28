module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The threshold is the local squared magnetic unit times a small
power of the ratio. The moment order is chosen after fixing both
the exponent loss and the desired negligible error. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

variable {I G K N A B v ε : ℝ} {k n : ℕ}

theorem cutoff (hn : 1 ≤ N) (hg : 0 ≤ G) (hv : 0 < v)
    (hK : 0 < K) (hk : (k:ℝ) ≤ ε*n) (hi : I ≤ G)
    (ha : A ≤ K * v^(n+1)) (hb : B ≤ K * v^(n+1)) :
    4*(N^ε*v)*I + 2/(N^ε*v)^n * (A+B) ≤
      4*(1+K)*v * (N^ε * G + 1/N^k) := by
  have hp := zero_lt_one.trans_le hn
  have he : N^k ≤ (N^ε)^n := by
    rw [← Real.rpow_mul_natCast hp.le,← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn hk
  have hh : 2/(N^ε*v)^n * (A+B) ≤ 4*K*v/N^k := by
    refine (mul_le_mul_of_nonneg_left (add_le_add ha hb) (by positivity)).trans ?_
    refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (by positivity) he)
    rw [mul_pow,pow_succ]
    field_simp
    ring_nf
    exact le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left hi (by positivity)) hh).trans ?_
  simp only [div_eq_mul_inv]
  linarith only [show 0 ≤ K*v*N^ε*G by positivity,show 0 ≤ v*(N^k)⁻¹ by positivity]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
