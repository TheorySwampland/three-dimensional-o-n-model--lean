module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Locality.Packed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Still.Clipped
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Give the clipped magnetic word and the two actual reference marks a common price. The exponential bound for the original functions is independent of the requested accuracy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality

open Real Density.Still

def ceiling (H J : ℝ) : ℝ := 2*H+J

variable {n j : ℕ} {ε H J Z : ℝ}

theorem charge_one (hJ : 1 ≤ J) (he : 0 ≤ ε) (j n : ℕ) :
    1 ≤ charge J (6*ε) j n :=
  one_le_mul_of_one_le_of_one_le (one_le_exp_iff.mpr (by positivity)) (one_le_pow₀ hJ)

theorem charge_le (hJ : 1 ≤ J) (he : 0 ≤ ε) (hu : ε ≤ 1) (hH : 3 ≤ H) (hn : n ≤ j) :
    charge J ε j n ≤ exp (ceiling H J*j) ∧
    charge J ε j n ≤ charge J (6*ε) j n := by
  have hb := zero_le_one.trans hJ
  have hj := Nat.cast_nonneg (α := ℝ) j
  refine ⟨?_,?_⟩
  · have hf := pow_le_pow_left₀ hb ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp J)) n
    refine (mul_le_mul_of_nonneg_left hf (exp_pos (ε*j)).le).trans ?_
    rw [← exp_natCast_mul,← exp_add,exp_le_exp,ceiling]
    linarith only [mul_le_mul_of_nonneg_right hu hj,mul_le_mul_of_nonneg_right hH hj,hj,
      mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hn) hb]
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (by linarith only [he]) hj)) (pow_nonneg hb _))

theorem pair_bound (hJ : 1 ≤ J) (j : ℕ) (H : ℝ) :
    exp (H*j)*exp (H*j) ≤ exp (ceiling H J*j) := by
  rw [← exp_add,exp_le_exp,ceiling]
  linarith only [mul_nonneg (zero_le_one.trans hJ) (Nat.cast_nonneg (α := ℝ) j)]

theorem difference (hj : 1 ≤ j) (H Z : ℝ) :
    exp (-(Z+H+1)*j)*exp (H*j)+exp (H*j)*exp (-(Z+H+1)*j) ≤ exp (-Z*j) := by
  have hh : 2 ≤ exp (j:ℝ) :=
    (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj] : (2:ℝ) ≤ j+1).trans (add_one_le_exp _)
  rw [mul_comm (exp (H*j)),← two_mul]
  exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq
    (by rw [← exp_add,← exp_add]; congr 1; ring)

theorem pair_output (hJ : 1 ≤ J) (ε : ℝ) (j n : ℕ) :
    exp (3*ε*j)*exp (3*ε*j) ≤ charge J (6*ε) j n := by
  rw [← exp_add,show 3*ε*j+3*ε*j = 6*ε*j by ring]
  exact le_mul_of_one_le_right (exp_pos _).le (one_le_pow₀ hJ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Locality
end
