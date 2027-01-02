module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Endcap.Template.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choose the analytic radius after the template cardinality is bounded and absorb both comparison errors. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template

open Real WordJet

def fraction (ε : ℝ) (q : ℕ) : ℝ := min 1 (ε/(4+3*q))

variable {j q k : ℕ} {B ε M : ℝ} {x y : Direction}

theorem fraction_mem (he : 0 < ε) (q : ℕ) : fraction ε q ∈ Set.Ioc (0:ℝ) 1 :=
  ⟨lt_min one_pos (by positivity),min_le_left ..⟩

theorem payment (q j : ℕ) (ε : ℝ) :
    exp (4*fraction ε q*j) * exp (price (3*fraction ε q) q*j) ≤ exp (ε*j) := by
  rw [← exp_add,exp_le_exp,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [price,show 4*fraction ε q+3*fraction ε q*q = fraction ε q*(4+3*q) by ring]
  exact (le_div_iff₀ (by positivity : 0 < (4+3*q:ℝ))).mp (min_le_right ..)

theorem total (hj : 1 ≤ j) (hb : 0 ≤ B)
    (hxy : testNorm k 1 (x-y) ≤ exp (-(M+1)*j))
    (hy : testNorm k 1 y ≤
      exp (4*fraction ε q*j)*exp (price (3*fraction ε q) q*j)*B + exp (-(M+1)*j)) :
    testNorm k 1 x ≤ exp (ε*j)*B + exp (-M*j) := by
  have hh : 2 ≤ exp (j:ℝ) :=
    (by linarith only [Nat.one_le_cast (α := ℝ) |>.mpr hj] : (2:ℝ) ≤ j+1).trans (add_one_le_exp _)
  have ha : 2*exp (-(M+1)*j) ≤ exp (-M*j) :=
    (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq
      (by rw [← exp_add]; congr 1; ring)
  have ht := map_add_le_add (testNorm k 1) (x-y) y
  rw [sub_add_cancel] at ht
  linarith only [ht,hxy,hy,ha,mul_le_mul_of_nonneg_right (payment q j ε) hb]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Endcap.Template
end
